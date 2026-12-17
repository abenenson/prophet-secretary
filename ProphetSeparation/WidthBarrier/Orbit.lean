module

public import ProphetSeparation.WidthBarrier.Matching
public import ProphetSeparation.WidthBarrier.Bridge
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Orienting hidden pairs

At a planted decision, simultaneous exchanges of the clocks in disjoint
pairs preserve the clock law. Each pair straddling the decision contributes
one observation in the past, read in the order of the earlier endpoints.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Finset
open scoped BigOperators

variable {n m k S : ℕ}

private lemma run_extend (d : Schedule S) (v : Fin (d.count + 1) → Bool) :
    d.run v = d.run (fun i : Fin d.count ↦ v i.castSucc) := by
  suffices ∀ a : Schedule S, a.count ≤ d.count →
      a.run v = a.run (fun i : Fin d.count ↦ v i.castSucc) from this _ le_rfl
  intro a
  induction a with
  | start => exact fun _ ↦ rfl
  | fixed a f ih =>
    intro h
    rw [Schedule.run, Schedule.run, ih h]
  | pair a f ih =>
    intro h
    have ha : a.count < d.count := h
    rw [Schedule.run, Schedule.run, dite_eq_left (Nat.lt_succ_of_lt ha), dite_eq_left ha, ih ha.le]
    rfl


section Exposed
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (C : Controller n k S) (free : Option (Fin n))
  (o : (ι → Bool) → Fin n → Timed n)
  (active : ι → Prop) (slot : ι → Fin n)

private def obs (r : ι → Bool) (l : List (Fin n)) := l.map (o r)

-- Work backwards through the newest-first history. The extra bit at a
-- straddling pair is appended to the chronological tape, not prepended.
private lemma expose (base : ι → Bool) (l : List (Fin n)) (hl : l.Nodup)
    (hinj : Set.InjOn slot {a | active a})
    (hrec : ∀ r h, record (visible C free) (obs o r h) = record (visible C free) (obs o base h))
    (hdep : ∀ r s i, i ∈ l → (∀ a, ¬active a → r a = s a) →
      (∀ a, active a → slot a = i → r a = s a) → o r i = o s i) :
    ∃ (d : Schedule S) (j : Fin d.count ↪ ι),
      (∀ a, a ∈ Set.range j ↔ active a ∧ slot a ∈ l) ∧
      ∀ r, (∀ a, ¬active a → r a = base a) →
        C.state free (obs o r l) = d.run (fun i ↦ r (j i)) := by
  induction l with
  | nil =>
    refine ⟨.start C.init, ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, ?_, fun _ _ ↦ rfl⟩
    simp [Schedule.count]
  | cons i l ih =>
    obtain ⟨hn,hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨d,j,hj,hr⟩ := ih hl' (fun r s b h ↦ hdep r s b (List.mem_cons_of_mem _ h))
    let step (p : Timed n) (y : Fin S) :=
      C.step l.length y (record (visible C free) (obs o base l)) p.1 p.2.1 p.2.2
    have hs (r : ι → Bool) (hb : ∀ a, ¬active a → r a = base a) :
        C.state free (obs o r (i :: l)) = (d.run (fun a ↦ r (j a))).bind (step (o r i)) := by
      change C.state free (o r i :: obs o r l) = _
      rw [Controller.state, hr r hb, hrec]
      simp only [obs, List.length_map, step]
    by_cases h : ∃ a, active a ∧ slot a = i
    · obtain ⟨a,ha,hi⟩ := h
      have hn' : a ∉ Set.range j := fun h ↦ hn (hi ▸ ((hj a).mp h).2)
      let f (z : Bool) := step (o (Function.update base a z) i)
      refine ⟨.pair d f, Fin.Embedding.snoc j hn', ?_, ?_⟩
      · intro b
        erw [Fin.Embedding.coe_snoc, Fin.range_snoc, Set.mem_insert_iff, hj, List.mem_cons]
        have he (h : active b) (e : slot b = i) : b = a := hinj h ha (e.trans hi.symm)
        grind
      · intro r hb
        have he : o r i = o (Function.update base a (r a)) i := by
          apply hdep _ _ _ List.mem_cons_self
          · intro b h
            rw [Function.update_of_ne (show b ≠ a by rintro rfl; contradiction), hb b h]
          intro b h e
          have : b = a := hinj h ha (e.trans hi.symm)
          simp [this]
        rw [hs r hb, he, Schedule.run]
        change _ = if h : d.count < d.count + 1 then _ else _
        erw [dite_eq_left (Nat.lt_succ_self _), run_extend d]
        erw [Fin.Embedding.coe_snoc j hn']
        erw [Fin.snoc_last]
        simp [f]
    · refine ⟨.fixed d (step (o base i)), j, ?_, ?_⟩
      · intro a
        erw [hj, List.mem_cons]
        grind
      · intro r hb
        have he := hdep r base i List.mem_cons_self hb (fun a ha hi ↦ (h ⟨a,ha,hi⟩).elim)
        rw [hs r hb, he, Schedule.run]
        rfl

private lemma exposed_average [DecidablePred active] (l : List (Fin n)) (hl : l.Nodup)
    (hinj : Set.InjOn slot {a | active a}) (hall : ∀ a, active a → slot a ∈ l)
    (hrec : ∀ r s h, record (visible C free) (obs o r h) = record (visible C free) (obs o s h))
    (hdep : ∀ r s i, i ∈ l → (∀ a, ¬active a → r a = s a) →
      (∀ a, active a → slot a = i → r a = s a) → o r i = o s i)
    (test : Fin S → Bool) (f : (ι → Bool) → ℝ)
    (hf : ∀ r, f r = if (C.state free (obs o r l)).any test then 1 else 0)
    (hm : Fintype.card ι ≤ m) {L : ℝ}
    (hP : ∀ P : Program m (S+1), (∑ i, |P.corr i|) ≤ L) :
    |𝔼 r, f r * ∑ a : {a // active a}, (if r a then 1 else -1)| ≤ L / 2 := by
  let e := Equiv.piEquivPiSubtypeProd active (fun _ ↦ Bool)
  let F (r : ι → Bool) := f r * ∑ a : {a // active a}, (if r a then 1 else -1)
  have he : (𝔼 r, F r) = 𝔼 z, F (e.symm z) :=
    Fintype.expect_equiv e _ _ (by simp)
  change |𝔼 r, F r| ≤ _
  rw [he, ← univ_product_univ, expect_product, expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun b _ ↦ ?_)
  let base := e.symm (fun _ ↦ false, b)
  obtain ⟨d,j,hj,hr⟩ := expose C free o active slot base l hl hinj (fun r ↦ hrec r base) hdep
  have hj' : ∀ a, a ∈ Set.range j ↔ active a :=
    fun a ↦ (hj a).trans ⟨And.left, fun h ↦ ⟨h,hall a h⟩⟩
  let J : Fin d.count ≃ {a // active a} :=
    Equiv.ofBijective (fun i ↦ ⟨j i, (hj' _).mp ⟨i,rfl⟩⟩)
      ⟨fun _ _ h ↦ j.injective (congrArg Subtype.val h), fun a ↦ by
        obtain ⟨i,hi⟩ := (hj' _).mpr a.property
        exact ⟨i,Subtype.ext hi⟩⟩
  have hd : d.count ≤ m := by simpa using (Fintype.card_le_of_embedding j).trans hm
  have hev : (𝔼 a, F (e.symm (a,b))) = d.imbalance test := by
    unfold Schedule.imbalance
    refine Fintype.expect_equiv (Equiv.arrowCongr J.symm (Equiv.refl Bool)) _ _ ?_
    intro a
    have hb : ∀ u, ¬active u → e.symm (a,b) u = base u := by
      intro u hu
      simp [base, e, hu]
    have ht (u : {a // active a}) : e.symm (a,b) u = a u := by simp [e, u.property]
    have ht' (i) : e.symm (a,b) (j i) = a (J i) := ht (J i)
    unfold F
    rw [hf, hr _ hb, ← Equiv.sum_comp J]
    simp only [ht, ht', Schedule.disagreement, bit]
    rfl
  rw [hev]
  obtain ⟨P,h⟩ := d.imbalance_le test hd
  linarith [hP P]

end Exposed


section Pairs

variable {A B : Finset (Fin n)} (e : A ↪ B) (hAB : Disjoint A B)

private def exchange (r : A → Bool) (i : Fin n) : Fin n :=
  if h : i ∈ A then if r ⟨i,h⟩ then e ⟨i,h⟩ else i
  else if h : ∃ a, (e a : Fin n) = i then if r h.choose then h.choose else i else i

private lemma left (r : A → Bool) (a : A) :
    exchange e r a = if r a then (e a : Fin n) else (a : Fin n) := by
  simp [exchange, a.property]

include hAB in
private lemma right (r : A → Bool) (a : A) :
    exchange e r (e a) = if r a then (a : Fin n) else (e a : Fin n) := by
  have hn : (e a : Fin n) ∉ A := fun h ↦ disjoint_left.mp hAB h (e a).property
  simp [exchange, hn]

private lemma outside (r : A → Bool) {i : Fin n}
    (ha : i ∉ A) (hb : ¬∃ a, (e a : Fin n) = i) : exchange e r i = i := by
  simp [exchange, ha, hb]

include hAB in
private lemma involutive (r : A → Bool) : Function.Involutive (exchange e r) := by
  intro i
  by_cases ha : i ∈ A
  · let a : A := ⟨i,ha⟩
    change exchange e r (exchange e r a) = (a : Fin n)
    cases h : r a <;> simp [left, right e hAB, h]
  by_cases hb : ∃ a, (e a : Fin n) = i
  · obtain ⟨a,rfl⟩ := hb
    cases h : r a <;> simp [left, right e hAB, h]
  simp [outside e r ha hb]

private def activePair (t : ℝ) (x : Draw n) (a : A) : Prop :=
  ¬ (t < x a ↔ t < x (e a))

private def earlier (t : ℝ) (x : Draw n) (a : A) : Fin n :=
  if t < x a then e a else a

private def orient (t : ℝ) (x : Draw n) (r : A → Bool) (a : A) :=
  if t < x a then !(r a) else r a

private lemma orient_inv (t : ℝ) (x : Draw n) : Function.Involutive (orient (A := A) t x) := by
  intro r
  funext a
  unfold orient
  split <;> simp

include hAB in
private lemma signed_sum (t : ℝ) (x : Draw n) (r : A → Bool)
    [DecidablePred (activePair e t x)] :
    pairDifference e t (x ∘ exchange e (orient t x r)) =
      ∑ a : {a // activePair e t x a}, (if r a then 1 else -1) := by
  unfold pairDifference
  rw [← Fintype.sum_subtype_add_sum_subtype (activePair e t x)
    (fun a ↦ pending t a (x ∘ exchange e (orient t x r)) -
      pending t (e a) (x ∘ exchange e (orient t x r)))]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · apply sum_congr rfl
    intro a _
    have ha := a.property
    simp only [pending, Function.comp_apply, left, right e hAB, orient]
    unfold activePair at ha
    split_ifs <;> grind
  · apply sum_eq_zero
    intro a _
    have ha := a.property
    simp only [pending, Function.comp_apply, left, right e hAB]
    unfold activePair at ha
    split_ifs <;> grind


include hAB in
private lemma earlier_inj (t : ℝ) (x : Draw n) : Function.Injective (earlier e t x) := by
  intro a b h
  unfold earlier at h
  split at h <;> split at h
  · exact e.injective (Subtype.ext h)
  · exact (disjoint_left.mp hAB b.property (h ▸ (e a).property)).elim
  · exact (disjoint_left.mp hAB a.property (h.symm ▸ (e b).property)).elim
  · exact Subtype.ext h

include hAB in
private lemma agree (t : ℝ) (x : Draw n) (r s : A → Bool) (i : Fin n) (hi : x i < t)
    (h0 : ∀ a, ¬activePair e t x a → r a = s a)
    (h1 : ∀ a, activePair e t x a → earlier e t x a = i → r a = s a) :
    exchange e (orient t x r) i = exchange e (orient t x s) i := by
  by_cases ha : i ∈ A
  · let a : A := ⟨i,ha⟩
    have he : r a = s a := by
      by_cases h : activePair e t x a
      · exact h1 a h (ite_eq_right (not_lt.mpr hi.le))
      exact h0 a h
    change exchange e _ a = exchange e _ a
    simp only [left, orient, he]
    rfl
  by_cases hb : ∃ a, (e a : Fin n) = i
  · obtain ⟨a,rfl⟩ := hb
    have he : r a = s a := by
      by_cases h : activePair e t x a
      · have h' : t < x a := by unfold activePair at h; grind
        exact h1 a h (ite_eq_left h')
      exact h0 a h
    simp only [right e hAB, orient, he]
    rfl
  simp only [outside e _ ha hb]

private def observation (v x : Draw n) (r : A → Bool) (i : Fin n) : Timed n :=
  (exchange e r i, x i, v (exchange e r i))

private lemma invisible (D : Finset (Fin n)) (ha : Disjoint A D) (hb : Disjoint B D)
    (v x : Draw n) (r s : A → Bool) (l : List (Fin n)) :
    record D (l.map (observation e v x r)) = record D (l.map (observation e v x s)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext j
    simp only [List.map_cons, observation, record, ih, List.length_map]
    by_cases hi : i ∈ A
    · let a : A := ⟨i,hi⟩
      have h (z : A → Bool) : exchange e z i ∉ D := by
        change exchange e z a ∉ D
        rw [left]
        split
        · exact disjoint_left.mp hb (e a).property
        exact disjoint_left.mp ha hi
      simp [h]
    by_cases hi' : ∃ a, (e a : Fin n) = i
    · obtain ⟨a,rfl⟩ := hi'
      have h (z : A → Bool) : exchange e z (e a) ∉ D := by
        simp only [exchange, hi, dite_false]
        split
        · split
          · exact disjoint_left.mp ha (Subtype.property _)
          exact disjoint_left.mp hb (e a).property
        exact disjoint_left.mp hb (e a).property
      simp [h]
    simp only [outside e _ hi hi']

end Pairs

/-- Earlier labels in newest-first order at a fixed decision time. -/
def prior (t : ℝ) (x : Draw n) :=
  ((List.ofFn (Tuple.sort x)).filter fun i ↦ decide (x i < t)).reverse

/-- Values stay attached to labels when dates change. -/
def history (t : ℝ) (v x : Draw n) : List (Timed n) :=
  (prior t x).map fun i ↦ (i,x i,v i)

/-- The indicator of surviving and passing a test of rank, record, and live state
at a fixed current observation. -/
def liveTest (C : Controller n k S) (free : Option (Fin n))
    (test : ℕ → Record n → Fin S → Bool) (h : List (Timed n)) : ℝ :=
  if (C.state free h).any (test h.length (record (visible C free) h)) then 1 else 0

private lemma perm_history (t : ℝ) (v x : Draw n) (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin n)) :
    history t v (x ∘ σ.symm) = (prior t x).map fun i ↦ (σ i, x i, v (σ i)) := by
  have hs : Tuple.sort (x ∘ σ.symm) = (Tuple.sort x).trans σ := by
    apply Equiv.ext
    intro j
    apply σ.symm.injective
    apply hx
    simpa using congrFun
      (Tuple.comp_perm_comp_sort_eq_comp_sort (f := x) (σ := σ.symm)) j
  have he : List.ofFn ((Tuple.sort x).trans σ) = (List.ofFn (Tuple.sort x)).map σ :=
    (List.map_ofFn (f := Tuple.sort x) (g := σ)).symm
  unfold history prior
  rw [hs, he, List.filter_map]
  simp [Function.comp_def]

private lemma mem_prior (t : ℝ) (x : Draw n) (i : Fin n) :
    i ∈ prior t x ↔ x i < t := by
  have hi := (List.mem_ofFn' (Tuple.sort x) i).mpr ((Tuple.sort x).surjective i)
  simp [prior, hi]


section Bound
variable {A B : Finset (Fin n)} (C : Controller n k S) (free : Option (Fin n))
  (test : ℕ → Record n → Fin S → Bool) (t : ℝ) (v : Draw n)

private lemma orbit (e : A ↪ B) (hAB : Disjoint A B)
    (ha : Disjoint A (visible C free)) (hb : Disjoint B (visible C free))
    (x : Draw n) (hx : Function.Injective x) (ht : ∀ i ∈ A ∪ B, x i ≠ t)
    (hm : A.card ≤ m) {L : ℝ} (hP : ∀ P : Program m (S+1), (∑ i, |P.corr i|) ≤ L) :
    |𝔼 r : A → Bool, liveTest C free test (history t v (x ∘ exchange e r)) *
      pairDifference e t (x ∘ exchange e r)| ≤ L / 2 := by
  classical
  let o (r : A → Bool) := observation e v x (orient t x r)
  let l := prior t x
  have hl : l.Nodup :=
    List.nodup_reverse.mpr ((List.nodup_ofFn.mpr (Tuple.sort x).injective).filter _)
  have hall (a : A) (h : activePair e t x a) : earlier e t x a ∈ l := by
    rw [mem_prior]
    have h' := ht a (mem_union_left _ a.property)
    have h'' := ht (e a) (mem_union_right _ (e a).property)
    unfold earlier
    unfold activePair at h
    split <;> grind
  have hrec (r s : A → Bool) (h : List (Fin n)) :
      record (visible C free) (obs o r h) = record (visible C free) (obs o s h) :=
    invisible e _ ha hb v x _ _ _
  let f (r : A → Bool) := liveTest C free test (obs o r l)
  let z : A → Bool := fun _ ↦ false
  have hf (r) : f r = if (C.state free (obs o r l)).any
      (test l.length (record (visible C free) (obs o z l))) then 1 else 0 := by
    unfold f liveTest
    rw [hrec r z]
    simp only [obs, List.length_map]
    rfl
  have hr := exposed_average C free o (activePair e t x) (earlier e t x) l hl
    (earlier_inj e hAB t x).injOn hall hrec (by
      intro r s i hi h0 h1
      unfold o observation
      rw [agree e hAB t x r s i ((mem_prior _ _ _).mp hi) h0 h1])
    _ f hf (by simpa using hm) hP
  refine le_trans (le_of_eq (congrArg abs ?_)) hr
  symm
  refine Fintype.expect_bijective _ (orient_inv t x).bijective _ _ ?_
  intro r
  have he : history t v (x ∘ exchange e (orient t x r)) = obs o r l :=
    perm_history t v x hx ((involutive e hAB (orient t x r)).toPerm _)
  rw [he, signed_sum e hAB]


/-- Fix the dates in a distinguished set, for instance the current and sure
labels, leaving the other coordinates unchanged. -/
def plant (U : Finset (Fin n)) (w x : Draw n) : Draw n :=
  fun i ↦ if i ∈ U then w i else x i

theorem plant_measurable (U : Finset (Fin n)) (w : Draw n) : Measurable (plant U w) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ U
  · simp only [plant, ite_eq_left h]
    exact measurable_const
  simp only [plant, ite_eq_right h]
  exact measurable_pi_apply i

private lemma avoid (i : Fin n) (z : ℝ) : ∀ᵐ x ∂dates n, x i ≠ z := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae (μ.ae_ne z)

/-- Planting distinct fixed dates still gives almost surely distinct dates. -/
theorem plant_injective {U : Finset (Fin n)} {w : Draw n} (hw : Set.InjOn w U) :
    ∀ᵐ x ∂dates n, Function.Injective (plant U w x) := by
  filter_upwards [show ∀ᵐ x ∂dates n, Function.Injective x from distinct_dates,
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun j ↦ avoid i (w j)))] with x hx h
  intro i j he
  unfold plant at he
  split at he <;> split at he
  · exact hw ‹i ∈ U› ‹j ∈ U› he
  · exact (h j i he.symm).elim
  · exact (h i j he).elim
  · exact hx he

private lemma plant_exchange (e : A ↪ B) {U : Finset (Fin n)}
    (hU : Disjoint (A ∪ B) U) (w x : Draw n) (r : A → Bool) :
    plant U w (x ∘ exchange e r) = plant U w x ∘ exchange e r := by
  funext i
  by_cases hi : i ∈ A ∪ B
  · have hi' : exchange e r i ∈ A ∪ B := by
      unfold exchange
      split_ifs <;> first | exact hi | exact mem_union_left _ (Subtype.property _) |
        exact mem_union_right _ (Subtype.property _)
    simp only [plant, Function.comp_apply, ite_eq_right (disjoint_left.mp hU hi),
      ite_eq_right (disjoint_left.mp hU hi')]
  have ha : i ∉ A := fun h ↦ hi (mem_union_left _ h)
  have hb : ¬∃ a, (e a : Fin n) = i :=
    fun ⟨a,h⟩ ↦ hi (mem_union_right _ (h ▸ (e a).property))
  simp [plant, outside e r ha hb]

private lemma plant_pair (e : A ↪ B) {U : Finset (Fin n)}
    (hU : Disjoint (A ∪ B) U) (w x : Draw n) :
    pairDifference e t (plant U w x) = pairDifference e t x := by
  apply sum_congr rfl
  intro a _
  simp only [pending, plant, ite_eq_right (disjoint_left.mp hU (mem_union_left _ a.property)),
    ite_eq_right (disjoint_left.mp hU (mem_union_right _ (e a).property))]


private lemma swap_average (e : A ↪ B) (hAB : Disjoint A B)
    {g : Draw n → ℝ} (hg : Integrable g (dates n)) :
    (∫ x, g x ∂dates n) = ∫ x, 𝔼 r, g (x ∘ exchange e r) ∂dates n := by
  have hp (r : A → Bool) :
      MeasurePreserving (fun x : Draw n ↦ x ∘ exchange e r) (dates n) (dates n) :=
    permute_dates ((involutive e hAB r).toPerm _)
  have hi (r) : Integrable (fun x ↦ g (x ∘ exchange e r)) (dates n) :=
    ((hp r).integrable_comp hg.aestronglyMeasurable).mpr hg
  have he (r) : (∫ x, g (x ∘ exchange e r) ∂dates n) = ∫ x, g x ∂dates n := by
    have h := integral_map (hp r).measurable.aemeasurable (f := g)
      (by rw [(hp r).map_eq]; exact hg.aestronglyMeasurable)
    rw [(hp r).map_eq] at h
    exact h.symm
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun r _ ↦ hi r)]
  simp [he]

/-- The paired imbalance against a live test, averaged over fresh clocks.
All marks, including those of the partners, are fixed. Only dates are exchanged.
The reference test need only be measurable on the original experiment. -/
theorem paired_bound (e : A ↪ B) (hAB : Disjoint A B)
    (ha : Disjoint A (visible C free)) (hb : Disjoint B (visible C free))
    {U : Finset (Fin n)} {w : Draw n} (hU : Disjoint (A ∪ B) U) (hw : Set.InjOn w U)
    (hf : AEStronglyMeasurable
      (fun x ↦ liveTest C free test (history t v (plant U w x))) (dates n))
    (hm : A.card ≤ m) {L : ℝ} (hP : ∀ P : Program m (S+1), (∑ i, |P.corr i|) ≤ L) :
    |∫ x, liveTest C free test (history t v (plant U w x)) * pairDifference e t x ∂dates n| ≤
      L / 2 := by
  let f (x : Draw n) := liveTest C free test (history t v (plant U w x))
  let g (x : Draw n) := f x * pairDifference e t x
  have hf' : MemLp f 2 (dates n) := MemLp.of_bound hf 1 (ae_of_all _ fun x ↦ by
    unfold f liveTest
    split <;> simp)
  have hp : MemLp (pairDifference e t) 2 (dates n) :=
    memLp_finsetSum univ fun a _ ↦
      (pending_mem t (a : Fin n)).sub (pending_mem t (e a : Fin n))
  have hg : Integrable g (dates n) := hf'.integrable_mul hp
  rw [swap_average e hAB hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := L / 2) ?_).trans (by simp)
  filter_upwards [plant_injective hw, ae_all_iff.mpr (fun i ↦ avoid i t)] with x hx ht
  have h (i) (hi : i ∈ A ∪ B) : plant U w x i ≠ t := by
    simpa [plant, disjoint_left.mp hU hi] using ht i
  rw [Real.norm_eq_abs]
  have he (r) : g (x ∘ exchange e r) =
      liveTest C free test (history t v (plant U w x ∘ exchange e r)) *
        pairDifference e t (plant U w x ∘ exchange e r) := by
    unfold g f
    rw [← plant_exchange e hU, plant_pair t e hU]
  simp_rw [he]
  exact orbit C free test t v e hAB ha hb _ hx h hm hP


/-- Measurability of the sorting permutation, including its tie convention. -/
theorem sort_event (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Draw n | σ = Tuple.sort x} := by
  simp only [Tuple.eq_sort_iff, Set.ofPred_and, Monotone, Function.comp_apply, IsStable,
    Set.ofPred_forall]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ ?_
  by_cases h : σ i ≤ σ j
  · simp [h]
  simp only [h, imp_false]
  have he : MeasurableSet {x : Draw n | x (σ i) = x (σ j)} :=
    measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  exact he.compl

/-- A measurable event for each fixed label list remains measurable on
substituting the actual newest-first prefix before the current arrival. -/
theorem prior_event (j : Fin n) (p : List (Fin n) → Draw n × Draw n → Prop)
    (hp : ∀ l, MeasurableSet {z | p l z}) :
    MeasurableSet {z | p (prior (z.1 j) z.1) z} := by
  let b (x : Draw n) (i : Fin n) := decide (x i < x j)
  have hb (a : Fin n → Bool) : MeasurableSet {x | b x = a} := by
    simp only [funext_iff, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have h : MeasurableSet {x : Draw n | x i < x j} :=
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    unfold b
    cases a i
    · simp only [decide_eq_false_iff_not, not_lt]
      exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    simpa using h
  have he : {z | p (prior (z.1 j) z.1) z} = ⋃ σ : Equiv.Perm (Fin n), ⋃ a,
      {z : Draw n × Draw n | σ = Tuple.sort z.1} ∩ {z | b z.1 = a} ∩
        {z | p ((List.ofFn σ).filter a).reverse z} := by
    ext z
    simp [prior, b, and_assoc]
  rw [he]
  exact MeasurableSet.iUnion fun σ ↦ MeasurableSet.iUnion fun a ↦
    ((measurable_fst (sort_event σ)).inter (measurable_fst (hb a))).inter (hp _)

/-- Survival times disagreement with the specified reference decision. -/
def disagreement (j : Fin n) (ref : Bool) (x v : Draw n) : ℝ :=
  let h := history (x j) v x
  if (C.state free h).isSome && (C.policy free h j (x j) (v j) != ref) then 1 else 0

theorem disagreement_measurable (j : Fin n) (ref : Bool) :
    Measurable fun z : Draw n × Draw n ↦ disagreement C free j ref z.1 z.2 := by
  let p (l : List (Fin n)) (z : Draw n × Draw n) :=
    C.state free (l.map fun i ↦ (i,z.1 i,z.2 i)) ≠ none ∧
      (C.state free ((j :: l).map fun i ↦ (i,z.1 i,z.2 i)) = none ↔ ref = false)
  have hp (l) : MeasurableSet {z | p l z} := by
    have h := (Controller.state_event C free l none).compl
    have hj := Controller.state_event C free (j :: l) none
    unfold p
    cases ref
    · simp only [iff_true, Set.ofPred_and]
      exact h.inter hj
    simp only [Bool.true_eq_false, iff_false, Set.ofPred_and]
    exact h.inter hj.compl
  unfold disagreement
  refine Measurable.ite ?_ measurable_const measurable_const
  have h := prior_event j p hp
  cases ref <;> simpa [p, Controller.policy, history, Option.isSome_iff_ne_none] using h


private def testAt (j : Fin n) (ref : Bool) (r : ℕ) (a : Record n) (y : Fin S) : Bool :=
  (C.step r y a j t (v j)).isNone != ref

private lemma testAt_eq (j : Fin n) (ref : Bool) (x : Draw n) (h : x j = t) :
    disagreement C free j ref x v =
      liveTest C free (testAt C t v j ref) (history t v x) := by
  simp only [disagreement, h, Controller.policy, Controller.state, liveTest]
  cases C.state free (history t v x) <;> rfl

open Real in
/-- Hidden matching at a planted current observation. The pools R and Z exclude
the current label and the free history label. Any distinct fixed clocks outside
the pools and all marks are permitted. Both state and survival remain random.
Here L is any upper bound on the absolute correlation sum for width S+1. -/
theorem hidden_matching {N : ℕ} (hm : 2 ≤ m) (hN : 4*m ≤ N) (hk : k ≤ m)
    (R Z : Finset (Fin n)) (hR : R.card ≤ m) (hZ : N-1 ≤ Z.card) (hd : Disjoint R Z)
    (hfree : Disjoint (R ∪ Z) free.toFinset)
    {U : Finset (Fin n)} {w : Draw n} (hU : Disjoint (R ∪ Z) U) (hw : Set.InjOn w U)
    (j : Fin n) (hj : j ∈ U) (ht : w j ∈ Set.Icc (0 : ℝ) 1) (ref : Bool)
    {L : ℝ} (hP : ∀ P : Program m (S+1), (∑ i, |P.corr i|) ≤ L) :
    |∫ x, disagreement C free j ref (plant U w x) v *
      (pendingCount (w j) R x - R.card * (1 - w j)) ∂dates n| ≤
      √(k : ℝ) / 2 + L / 2 + m / (2 * √((N-k-1 : ℕ) : ℝ)) := by
  let A := R \ C.K
  let D := R ∩ C.K
  let B := Z \ C.K
  have hA : A ⊆ R := sdiff_subset
  have hB : B ⊆ Z := sdiff_subset
  have hu : A ∪ D = R := by ext; simp [A, D]
  have ha := (card_le_card hA).trans hR
  have hd' : D.card ≤ k := (card_le_card inter_subset_right).trans C.budget
  have hb : N-k-1 ≤ B.card := by
    have h := card_le_card (show Z ⊆ B ∪ C.K by
      intro i hi
      by_cases he : i ∈ C.K
      · exact mem_union_right _ he
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩))
    have := card_union_le B C.K
    have := C.budget
    omega
  have hAD : Disjoint A D :=
    disjoint_left.mpr fun _ a d ↦ (mem_sdiff.mp a).2 (mem_inter.mp d).2
  have hvis : Disjoint (A ∪ B) (visible C free) := by
    apply disjoint_union_right.mpr
    refine ⟨disjoint_left.mpr ?_, hfree.mono_left (union_subset_union hA hB)⟩
    intro i hi
    rcases mem_union.mp hi with h | h <;> exact (mem_sdiff.mp h).2
  let f (x : Draw n) := disagreement C free j ref (plant U w x) v
  have hf : Measurable f := by
    let p : Draw n → Draw n × Draw n := fun x ↦ (plant U w x,v)
    have hp : Measurable p := (plant_measurable U w).prodMk measurable_const
    have h := (disagreement_measurable C free j ref).comp hp
    exact h
  have hf' (x) : |f x| ≤ 1 := by
    simp only [f, disagreement]
    split <;> simp
  have he : f = fun x ↦ liveTest C free (testAt C (w j) v j ref)
      (history (w j) v (plant U w x)) :=
    funext fun x ↦ testAt_eq C free (w j) v j ref (plant U w x) (by simp [plant, hj])
  have h := unmatch ht A B D hAD (by omega) (by omega) f hf.aestronglyMeasurable hf'
    (L := L / 2) (by
      intro e
      rw [he]
      obtain ⟨h1,h2⟩ := disjoint_union_left.mp hvis
      exact paired_bound C free (testAt C (w j) v j ref) (w j) v e (hd.mono hA hB) h1 h2
        (hU.mono_left (union_subset_union hA hB)) hw
        (by rw [← he]; exact hf.aestronglyMeasurable) ha hP)
  rw [hu] at h
  refine h.trans (add_le_add (add_le_add ?_ le_rfl) ?_)
  · exact div_le_div_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr hd')) (by norm_num)
  · have hpos : 0 < (N-k-1 : ℕ) := by omega
    exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ha) (by positivity)
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hb)) (by norm_num))


open Real in
/-- Integrate out marks and the planted dates, allowing an arbitrary law for
them independent of the fresh clocks. In particular one may fix a side of the
current time for the sure date. The reference decision is fixed. -/
theorem hidden_matching_average {N : ℕ} (hm : 2 ≤ m) (hN : 4*m ≤ N) (hk : k ≤ m)
    (R Z : Finset (Fin n)) (hR : R.card ≤ m) (hZ : N-1 ≤ Z.card) (hd : Disjoint R Z)
    (hfree : Disjoint (R ∪ Z) free.toFinset)
    {U : Finset (Fin n)} (hU : Disjoint (R ∪ Z) U)
    (j : Fin n) (hj : j ∈ U) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ref : Bool)
    (μ : Measure (Draw n × Draw n)) [IsProbabilityMeasure μ]
    (hw : ∀ᵐ z ∂μ, Set.InjOn z.1 U ∧ z.1 j = t)
    {L : ℝ} (hP : ∀ P : Program m (S+1), (∑ i, |P.corr i|) ≤ L) :
    |∫ p, disagreement C free j ref (plant U p.2.1 p.1) p.2.2 *
      (pendingCount t R p.1 - R.card * (1 - t)) ∂(dates n).prod μ| ≤
      √(k : ℝ) / 2 + L / 2 + m / (2 * √((N-k-1 : ℕ) : ℝ)) := by
  let q (p : Draw n × Draw n × Draw n) := (plant U p.2.1 p.1,p.2.2)
  have hq : Measurable q := by
    refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_) (by fun_prop)
    by_cases h : i ∈ U <;> simp only [plant, h, ↓reduceIte] <;> fun_prop
  let f (p : Draw n × Draw n × Draw n) := disagreement C free j ref (q p).1 (q p).2
  have hf : MemLp f 2 ((dates n).prod μ) := by
    have h := (disagreement_measurable C free j ref).comp hq
    apply MemLp.of_bound (show Measurable f from h).aestronglyMeasurable 1
    exact ae_of_all _ fun p ↦ by simp only [f, disagreement]; split <;> simp
  have hc : MemLp (pendingCount t R) 2 (dates n) := memLp_finsetSum _ fun i _ ↦ pending_mem t i
  have hg := (hc.sub (memLp_const (R.card * (1 - t)))).comp_measurePreserving
    (measurePreserving_fst (μ := dates n) (ν := μ))
  have hi := hf.integrable_mul hg
  erw [integral_prod_symm _ hi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (C := √(k : ℝ) / 2 + L / 2 + m / (2 * √((N-k-1 : ℕ) : ℝ))) ?_).trans (by simp)
  filter_upwards [hw] with z hz
  rw [Real.norm_eq_abs]
  have h := hidden_matching C free z.2 hm hN hk R Z hR hZ hd hfree hU hz.1 j hj
    (hz.2.symm ▸ ht) ref hP
  rw [hz.2] at h
  exact h

end Bound

end ProphetSeparation.WidthBarrier
