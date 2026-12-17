module

public import ProphetSeparation.WidthBarrier.Model
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Independent dates and the positional recursion

`timedReward_liftPolicy` identifies the reward of a policy ignoring dates with
its reward under the recursion that draws a uniform next label.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Finset
open scoped BigOperators Nat

variable {n : ℕ}

private abbrev clock : Measure ℝ := volume.restrict (Set.Ioc 0 1)

private instance : IsProbabilityMeasure clock := by
  constructor
  simp [clock, Real.volume_Ioc]


private abbrev clocks (n : ℕ) := Measure.pi fun _ : Fin n ↦ clock

/-- Updating a single coordinate with an independent draw preserves the
product law, for clocks and for arbitrary, possibly atomic, marks. -/
theorem refresh (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n) :
    MeasurePreserving (fun p : Draw n × ℝ ↦ Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update', (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have he : (fun p : Draw n × ℝ ↦ Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i Set.univ) ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, by simpa using h i⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using h j
    · rintro ⟨h, h'⟩ j
      by_cases hj : j = i
      · simp [hj, h']
      · simpa [hj] using h j
  rw [Measure.map_apply measurable_update' (.univ_pi hs), he, Measure.prod_prod, Measure.pi_pi,
    ← prod_erase_mul _ _ (mem_univ i), Function.update_self, measure_univ, mul_one,
    ← prod_erase_mul _ (fun j ↦ μ j (s j)) (mem_univ i)]
  exact congrArg (· * μ i (s i)) (prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (mem_erase.mp hj).1])

/-- Independent uniform clocks have no ties. -/
theorem distinct_dates :
    ∀ᵐ t ∂(Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)),
      Function.Injective t := by
  have aux (i j : Fin n) (hne : i ≠ j) : ∀ᵐ t ∂clocks n, t i ≠ t j := by
    have h := refresh (fun _ : Fin n ↦ clock) i
    have hm : MeasurableSet {t : Draw n | t i ≠ t j} :=
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
    unfold clocks
    rw [← h.map_eq, ae_map_iff h.measurable.aemeasurable hm]
    apply (Measure.ae_prod_iff_ae_ae (h.measurable hm)).mpr
    exact ae_of_all _ fun t ↦ by
      simpa only [Set.mem_ofPred_eq, Function.update_self, Function.update_of_ne hne.symm]
        using clock.ae_ne (t j)
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    ae_all_iff.mpr (aux i j)] with t ht
  exact fun i j hij ↦ by_contra fun hn ↦ ht i j hn hij

private def region (σ : Equiv.Perm (Fin n)) : Set (Draw n) :=
  {t | Monotone (t ∘ σ)}

private lemma region_meas (σ : Equiv.Perm (Fin n)) : MeasurableSet (region σ) := by
  simp only [region, Monotone, Function.comp_apply, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

private lemma region_eq (σ : Equiv.Perm (Fin n)) :
    clocks n (region σ) = clocks n (region 1) := by
  have hp := measurePreserving_piCongrLeft (α := fun _ : Fin n ↦ ℝ)
    (fun _ ↦ clock) σ
  refine (hp.measure_preimage_equiv (region σ)).symm.trans ?_
  congr 1
  ext t
  simp [region, Monotone, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

private def pick (σ : Equiv.Perm (Fin n)) : Draw n → ℝ :=
  (region σ).indicator 1

private lemma pick_int (σ : Equiv.Perm (Fin n)) : Integrable (pick σ) (clocks n) :=
  (integrable_const _).indicator (region_meas σ)

private lemma pick_sum {t : Draw n} (ht : Function.Injective t)
    (f : Equiv.Perm (Fin n) → ℝ) : ∑ σ, pick σ t * f σ = f (Tuple.sort t) := by
  rw [sum_eq_single_of_mem (Tuple.sort t) (mem_univ _)]
  · rw [pick, Set.indicator_of_mem (show t ∈ region _ from Tuple.monotone_sort _),
      Pi.one_apply, one_mul]
  intro σ _ hσ
  have hn : t ∉ region σ := by
    intro hm
    have he := Tuple.unique_monotone (f := t) (σ := σ) hm (Tuple.monotone_sort _)
    exact hσ (Equiv.ext fun i ↦ ht (congrFun he i))
  rw [pick, Set.indicator_of_notMem hn, zero_mul]

private lemma pick_mass (σ : Equiv.Perm (Fin n)) :
    (n.factorial : ℝ) * (∫ t, pick σ t ∂clocks n) = 1 := by
  calc
    _ = ∑ τ : Equiv.Perm (Fin n), ∫ t, pick σ t ∂clocks n := by
      simp [Fintype.card_perm]
    _ = ∑ τ : Equiv.Perm (Fin n), ∫ t, pick τ t ∂clocks n := by
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [pick, pick, integral_indicator_one (region_meas σ),
        integral_indicator_one (region_meas τ)]
      simp only [Measure.real, region_eq σ, region_eq τ]
    _ = ∫ _ : Draw n, (1 : ℝ) ∂clocks n := by
      rw [← integral_finsetSum _ (fun τ _ ↦ pick_int τ)]
      apply integral_congr_ae
      filter_upwards [distinct_dates] with t ht
      simpa using pick_sum ht (fun _ ↦ 1)
    _ = _ := by simp

private lemma sorted_average (I : General.Instance n) (F : Equiv.Perm (Fin n) → Draw n → ℝ)
    (hi : ∀ σ, Integrable (F σ) (Measure.pi I.law)) :
    (n.factorial : ℝ) * (∫ z, F (Tuple.sort z.1) z.2 ∂sampleLaw I) =
      ∑ σ, ∫ x, F σ x ∂Measure.pi I.law := by
  let G (σ : Equiv.Perm (Fin n)) (z : Draw n × Draw n) := pick σ z.1 * F σ z.2
  have hg (σ) : Integrable (G σ) (sampleLaw I) := (pick_int σ).mul_prod (hi σ)
  have he : (fun z ↦ F (Tuple.sort z.1) z.2) =ᵐ[sampleLaw I] fun z ↦ ∑ σ, G σ z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae distinct_dates] with z hz
    exact (pick_sum hz (fun σ ↦ F σ z.2)).symm
  rw [integral_congr_ae he, integral_finsetSum _ (fun σ _ ↦ hg σ), mul_sum]
  apply sum_congr rfl
  intro σ _
  unfold G sampleLaw
  rw [integral_prod_mul, ← mul_assoc, pick_mass, one_mul]

private def orders (A : Finset (Fin n)) := A.toList.permutations.toFinset

private lemma mem_orders {A : Finset (Fin n)} {l : List (Fin n)} :
    l ∈ orders A ↔ l.Nodup ∧ ∀ i, i ∈ l ↔ i ∈ A := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr A.nodup_toList, fun i ↦ h.mem_iff.trans mem_toList⟩
  rintro ⟨h, he⟩
  exact (List.perm_ext_iff_of_nodup h A.nodup_toList).mpr fun i ↦ (he i).trans mem_toList.symm

private lemma card_orders (A : Finset (Fin n)) : #(orders A) = A.card.factorial := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ A.nodup_toList),
    List.length_permutations, length_toList]

private lemma all_orders (f : List (Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), f (List.ofFn σ)) = ∑ l ∈ orders univ, f l := by
  let e : Equiv.Perm (Fin n) ↪ List (Fin n) :=
    ⟨fun σ ↦ List.ofFn σ, fun _ _ h ↦ Equiv.ext (congrFun (List.ofFn_injective h))⟩
  have he : univ.map e = orders univ := by
    apply eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨σ, _, rfl⟩ := mem_map.mp hl
      apply mem_orders.mpr
      exact ⟨List.nodup_ofFn.mpr σ.injective, fun i ↦ by
        change i ∈ List.ofFn σ ↔ _
        exact iff_of_true ((List.mem_ofFn' σ i).mpr (σ.surjective i)) (mem_univ _)⟩
    simp [card_orders, Fintype.card_perm]
  rw [← he, sum_map]
  rfl

private lemma orders_cons {A : Finset (Fin n)} {i : Fin n} {l : List (Fin n)} :
    i :: l ∈ orders A ↔ i ∈ A ∧ l ∈ orders (A.erase i) := by
  simp only [mem_orders, List.nodup_cons, List.mem_cons, mem_erase]
  grind

private lemma orders_sum (A : Finset (Fin n)) (ha : 0 < A.card)
    (f : List (Fin n) → ℝ) :
    (∑ l ∈ orders A, f l) = ∑ i ∈ A, ∑ l ∈ orders (A.erase i), f (i :: l) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun p _ ↦ p.1 :: p.2) (fun p hp ↦ orders_cons.mpr (mem_sigma.mp hp))
    ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨i,l⟩ _ ⟨j,r⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  rintro (_ | ⟨i,l⟩) hl
  · obtain ⟨i, hi⟩ := card_pos.mp ha
    exact (List.not_mem_nil ((mem_orders.mp hl).2 i |>.mpr hi)).elim
  · exact ⟨⟨i,l⟩, mem_sigma.mpr (orders_cons.mp hl), rfl⟩

private def onList (π : Policy n) (x : Draw n) : History n → List (Fin n) → ℝ
  | _, [] => 0
  | h, i :: l => if π h i (x i) then x i else onList π x ((i, x i) :: h) l

private lemma lift_eq (π : Policy n) (t x : Draw n) (h : List (Timed n)) (l : List (Fin n)) :
    playTimed (liftPolicy π) t x h l = onList π x (h.map fun p ↦ (p.1, p.2.2)) l := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih => simp [playTimed, onList, liftPolicy, ih]

private lemma onList_update (π : Policy n) (x : Draw n) (i : Fin n) (v : ℝ)
    (h : History n) (l : List (Fin n)) (hi : i ∉ l) :
    onList π (Function.update x i v) h l = onList π x h l := by
  induction l generalizing h with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    simp [onList, Function.update_of_ne (Ne.symm hi.1), ih _ hi.2]

variable {π : Policy n}

private lemma onList_meas (hπ : General.Admissible π)
    (H : List (Fin n × (Draw n → ℝ))) (hH : ∀ p ∈ H, Measurable p.2)
    (l : List (Fin n)) :
    Measurable fun x ↦ onList π x (General.observe H x) l := by
  induction l generalizing H with
  | nil => exact measurable_const
  | cons i l ih =>
    let g (x : Draw n) := x i
    have hg : Measurable g := measurable_pi_apply _
    refine Measurable.ite (hπ H hH i g hg) hg ?_
    exact ih ((i,g) :: H) (by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact hg
      exact hH _ h)

variable (I : General.Instance n)

private lemma onList_int (hπ : General.Admissible π) (h : History n) (l : List (Fin n)) :
    Integrable (fun x ↦ onList π x h l) (Measure.pi I.law) := by
  let H := h.map fun p ↦ (p.1, fun _ : Draw n ↦ p.2)
  have hm := onList_meas hπ H (by
    intro p hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact measurable_const) l
  simp [H, General.observe, Function.comp_def] at hm
  refine I.finite.mono' hm.aestronglyMeasurable ?_
  filter_upwards [General.ae_nonneg I] with x hx
  clear hm H
  induction l generalizing h with
  | nil =>
    simp only [onList, norm_zero]
    unfold best
    split
    next h => exact le_sup'_of_le _ (Classical.choose_spec h) (hx _)
    exact le_rfl
  | cons i l ih =>
    rw [onList]
    split
    · rw [Real.norm_of_nonneg (hx i)]
      exact General.le_best x i
    exact ih _

private lemma integrate_refresh (i : Fin n) {f : Draw n → ℝ}
    (hf : Integrable f (Measure.pi I.law)) :
    (∫ x, f x ∂Measure.pi I.law) =
      ∫ v, ∫ x, f (Function.update x i v) ∂Measure.pi I.law ∂I.law i := by
  have hp := refresh I.law i
  have hi := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have he := integral_map hp.measurable.aemeasurable (f := f)
    (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hp.map_eq] at he
  exact he.trans (integral_prod_symm _ hi)

private lemma expected_orders (hπ : General.Admissible π)
    (k : ℕ) (A : Finset (Fin n)) (hA : A.card = k) (h : History n) :
    (∫ x, ∑ l ∈ orders A, onList π x h l ∂Measure.pi I.law) =
      (k.factorial : ℝ) * General.play I π k A h := by
  induction k generalizing A h with
  | zero =>
    rw [card_eq_zero.mp hA]
    simp [orders, onList, General.play]
  | succ k ih =>
    have ha : 0 < A.card := hA.symm ▸ Nat.succ_pos _
    simp_rw [orders_sum A ha]
    have hi (i : Fin n) : Integrable
        (fun x ↦ ∑ l ∈ orders (A.erase i), onList π x h (i :: l)) (Measure.pi I.law) :=
      integrable_finsetSum _ fun l _ ↦ onList_int I hπ _ _
    rw [integral_finsetSum _ (fun i _ ↦ hi i), General.play, General.nextMean, hA,
      Nat.factorial_succ, Nat.cast_mul]
    have hs : (↑(k + 1) : ℝ) ≠ 0 := by positivity
    rw [mul_assoc, mul_left_comm, mul_div_cancel₀ _ hs, mul_sum]
    apply sum_congr rfl
    intro i hiA
    have hc : (A.erase i).card = k := by rw [card_erase_of_mem hiA, hA]; rfl
    rw [integrate_refresh I i (hi i), ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun v ↦ ?_
    have he (x : Draw n) (l : List (Fin n)) (hl : l ∈ orders (A.erase i)) :
        onList π (Function.update x i v) h (i :: l) =
        if π h i v then v else onList π x ((i,v) :: h) l := by
      have hn : i ∉ l := fun ht ↦ notMem_erase _ _ ((mem_orders.mp hl).2 i |>.mp ht)
      rw [onList, Function.update_self, onList_update _ _ _ _ _ _ hn]
    simp_rw [fun x ↦ sum_congr rfl (he x)]
    split
    · simp [card_orders, hc]
    · exact ih _ hc _

/-- Ignoring dates reproduces the positional reward with an independent draw
from the next uniformly chosen remaining label at each step. -/
theorem timedReward_liftPolicy (π : Policy n) (hπ : General.Admissible π) :
    timedReward I (liftPolicy π) = General.reward I π := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  simp only [timedReward, payoff, lift_eq, List.map_nil, General.reward]
  rw [sorted_average I (fun σ x ↦ onList π x [] (List.ofFn σ))
    (fun σ ↦ onList_int I hπ _ _)]
  rw [all_orders (fun l ↦ ∫ x, onList π x [] l ∂Measure.pi I.law),
    ← integral_finsetSum _ (fun l _ ↦ onList_int I hπ [] l)]
  exact expected_orders I hπ n univ (by simp) []

variable {k S : ℕ}

private def past (l : List (Fin n)) (z : Draw n × Draw n) : List (Timed n) :=
  l.map fun i ↦ (i, z.1 i, z.2 i)

variable (C : Controller n k S) (free : Option (Fin n))
variable {X : Type} [MeasurableSpace X]

private def regular (h : X → List (Timed n)) (r : ℕ) : Prop :=
  (∀ z, (h z).length = r) ∧ (Measurable fun z ↦ record (visible C free) (h z)) ∧
    ∀ a, MeasurableSet {z | C.state free (h z) = a}

private lemma regular_nil : regular C free (fun _ : X ↦ []) 0 := by
  exact ⟨fun _ ↦ rfl, measurable_const, fun a ↦ by simp [Controller.state]⟩

private lemma regular_cons {h : X → List (Timed n)} {r : ℕ} (hh : regular C free h r)
    (i : Fin n) {t v : X → ℝ} (ht : Measurable t) (hv : Measurable v) :
    regular C free (fun z ↦ (i,t z,v z) :: h z) (r+1) := by
  obtain ⟨hl,hm,hs⟩ := hh
  refine ⟨fun z ↦ by simp [hl], ?_, ?_⟩
  · apply Measurable.of_eval
    intro j
    simp only [record, hl]
    by_cases e : j = i ∧ i ∈ visible C free
    · simp only [ite_eq_left e]
      fun_prop
    simp only [ite_eq_right e]
    exact (measurable_pi_apply j).comp hm
  intro a
  let p (z : X) := (record (visible C free) (h z), t z, v z)
  have hp : Measurable p := hm.prodMk (ht.prodMk hv)
  let next (u : Option (Fin S)) (z : X) :=
    u.bind fun y ↦ C.step r y (p z).1 i (p z).2.1 (p z).2.2
  have he : {z | C.state free ((i,t z,v z) :: h z) = a} =
      ⋃ u, {z | C.state free (h z) = u} ∩ {z | next u z = a} := by
    ext z
    simp [Controller.state, next, p, hl]
  rw [he]
  refine MeasurableSet.iUnion fun u ↦ (hs u).inter ?_
  cases u with
  | none => simp [next]
  | some y => exact hp (C.borel r y i a)

/-- At any fixed sequence of past labels, each event describing the resulting
controller state is measurable in the clock and value vectors. -/
theorem Controller.state_event (l : List (Fin n)) (a : Option (Fin S)) :
    MeasurableSet {z : Draw n × Draw n |
      C.state free (l.map fun i ↦ (i,z.1 i,z.2 i)) = a} := by
  suffices regular C free (past l) l.length from this.2.2 a
  induction l with
  | nil => exact regular_nil C free
  | cons i l ih =>
    exact regular_cons C free ih i ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)

/-- Insert dates by chronological rank into a newest-first history. -/
def stamp (d : ℕ → ℝ) : History n → List (Timed n)
  | [] => []
  | (i,v) :: h => (i,d h.length,v) :: stamp d h

/-- Positional policy obtained by supplying a predetermined date at each rank. -/
def fixedDates (d : ℕ → ℝ) : Policy n :=
  fun h i v ↦ C.policy free (stamp d h) i (d h.length) v

theorem fixed_admissible (d : ℕ → ℝ) : General.Admissible (fixedDates C free d) := by
  intro X m l hl i v hv
  have hh : regular C free (fun x ↦ stamp d (General.observe l x)) l.length := by
    induction l with
    | nil => exact regular_nil C free
    | cons p l ih =>
      obtain ⟨j,w⟩ := p
      simp only [General.observe, List.map_cons, stamp, List.length_map]
      exact regular_cons C free (ih fun q h ↦ hl q (List.mem_cons_of_mem _ h)) j
        measurable_const (hl _ List.mem_cons_self)
  simpa only [fixedDates, Controller.policy, General.observe, List.length_map,
    Option.isNone_iff_eq_none] using
    (regular_cons C free hh i (measurable_const (a := d l.length)) hv).2.2 none

private lemma timed_meas (l h : List (Fin n)) :
    Measurable fun z : Draw n × Draw n ↦ playTimed (C.policy free) z.1 z.2 (past h z) l := by
  induction l generalizing h with
  | nil => exact measurable_const
  | cons i l ih =>
    have he : MeasurableSet {z | C.policy free (past h z) i (z.1 i) (z.2 i)} := by
      simpa only [Controller.policy, Option.isNone_iff_eq_none, past, List.map_cons]
        using Controller.state_event C free (i :: h) none
    exact Measurable.ite he ((measurable_pi_apply i).comp measurable_snd) (ih (i :: h))

private lemma reward_bounds (π : TimedPolicy n) (t x : Draw n) (hx : ∀ i, 0 ≤ x i)
    (l : List (Fin n)) (h : List (Timed n)) :
    playTimed π t x h l ∈ Set.Icc 0 (best x) := by
  induction l generalizing h with
  | nil =>
    refine ⟨le_rfl, ?_⟩
    rw [playTimed, best]
    split
    next h => exact le_sup'_of_le _ (Classical.choose_spec h) (hx _)
    exact le_rfl
  | cons i l ih =>
    rw [playTimed]
    split
    · exact ⟨hx i, General.le_best x i⟩
    exact ih _

private lemma ae_payoff (π : TimedPolicy n) :
    ∀ᵐ z ∂sampleLaw I, payoff π z ∈ Set.Icc 0 (best z.2) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (General.ae_nonneg I)] with z hz
  exact reward_bounds π _ _ hz _ _

/-- Every controller payoff is integrable, including date-dependent rules. -/
theorem Controller.integrable_payoff : Integrable (payoff (C.policy free)) (sampleLaw I) := by
  let F (σ : Equiv.Perm (Fin n)) (z : Draw n × Draw n) :=
    playTimed (C.policy free) z.1 z.2 [] (List.ofFn σ)
  have hm (σ) : Measurable (F σ) := timed_meas C free _ []
  have h : Measurable fun z ↦ ∑ σ, pick σ z.1 * F σ z :=
    Finset.measurable_sum _ fun σ _ ↦
      ((measurable_const.indicator (region_meas σ)).comp measurable_fst).mul (hm σ)
  have he : (fun z ↦ ∑ σ, pick σ z.1 * F σ z) =ᵐ[sampleLaw I] payoff (C.policy free) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae distinct_dates] with z hz
    exact pick_sum hz (fun σ ↦ F σ z)
  refine (I.finite.comp_snd (clocks n)).mono' (h.aestronglyMeasurable.congr he) ?_
  filter_upwards [ae_payoff I (C.policy free)] with z hz
  rw [Real.norm_of_nonneg hz.1]
  exact hz.2



private lemma play_fixed (d : ℕ → ℝ) (t x : Draw n) (h : History n) (l : List (Fin n))
    (ht : ∀ j (hj : j < l.length), t l[j] = d (h.length + j)) :
    playTimed (C.policy free) t x (stamp d h) l = onList (fixedDates C free d) x h l := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    have he : t i = d h.length := by exact (ht 0 (by simp)).trans (by simp)
    rw [playTimed, onList, he]
    refine if_congr Iff.rfl rfl (ih ((i,x i) :: h) ?_)
    intro j hj
    exact (ht (j+1) (by simpa using hj)).trans (by simp [Nat.add_assoc, Nat.add_comm 1])

/-- Increasing order statistics, extended by zero beyond the final rank. -/
def statistics (t : Draw n) (j : ℕ) :=
  if h : j < n then t (Tuple.sort t ⟨j,h⟩) else 0

private lemma permuted (t x : Draw n) (ht : Function.Injective t) (σ : Equiv.Perm (Fin n)) :
    payoff (C.policy free) (t ∘ σ.symm,x) =
      onList (fixedDates C free (statistics t)) x [] (List.ofFn ((Tuple.sort t).trans σ)) := by
  have hs : Tuple.sort (t ∘ σ.symm) = (Tuple.sort t).trans σ := by
    apply Equiv.ext
    intro j
    apply σ.symm.injective
    apply ht
    simpa using congrFun
      (Tuple.comp_perm_comp_sort_eq_comp_sort (f := t) (σ := σ.symm)) j
  simp only [payoff, hs]
  apply play_fixed C free (statistics t) _ _ []
  intro j hj
  simp only [List.length_ofFn] at hj
  simp [statistics, hj]


/-- Renaming labels preserves the joint law of independent uniform dates. -/
theorem permute_dates (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun t : Draw n ↦ t ∘ σ.symm)
      (Measure.pi fun _ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))
      (Measure.pi fun _ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have he : (fun t : Draw n ↦ t ∘ σ.symm) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ) := by
    funext t i
    obtain ⟨j,rfl⟩ := σ.surjective i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [he]
  exact measurePreserving_piCongrLeft (α := fun _ ↦ ℝ) (fun _ ↦ clock) σ

/-- Timed reward is the average of the positional rewards at fixed ordered dates.
For fixed order statistics the controller induces a positional policy.
Averaging over permutations of the date coordinates makes the order uniform
without changing these statistics or any label's value. -/
theorem Controller.reward_eq_average :
    Integrable (fun t ↦ General.reward I (fixedDates C free (statistics t)))
      (Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
    C.reward I free = ∫ t, General.reward I (fixedDates C free (statistics t))
      ∂(Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  let g (t : Draw n) := ∫ x, payoff (C.policy free) (t,x) ∂Measure.pi I.law
  have hi : Integrable (payoff (C.policy free)) ((clocks n).prod (Measure.pi I.law)) :=
    Controller.integrable_payoff I C free
  have hg : Integrable g (clocks n) := hi.integral_prod_left
  let f (σ : Equiv.Perm (Fin n)) (t : Draw n) := g (t ∘ σ.symm)
  have hf (σ) : Integrable (f σ) (clocks n) :=
    ((permute_dates σ).integrable_comp hg.aestronglyMeasurable).mpr hg
  have he (σ) : (∫ t, f σ t ∂clocks n) = C.reward I free := by
    have hp := permute_dates σ
    have hm := integral_map hp.measurable.aemeasurable (f := g)
      (by rw [hp.map_eq]; exact hg.aestronglyMeasurable)
    rw [hp.map_eq] at hm
    exact hm.symm.trans (integral_prod _ hi).symm
  let R (t : Draw n) := General.reward I (fixedDates C free (statistics t))
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hr : (fun t ↦ ∑ σ, f σ t) =ᵐ[clocks n] fun t ↦ (n.factorial : ℝ) * R t := by
    filter_upwards [distinct_dates] with t ht
    let π := fixedDates C free (statistics t)
    have hp : General.Admissible π := fixed_admissible C free (statistics t)
    let F (l : List (Fin n)) := ∫ x, onList π x [] l ∂Measure.pi I.law
    have eq (σ) : f σ t = F (List.ofFn (σ * Tuple.sort t)) := by
      exact integral_congr_ae (ae_of_all _ fun x ↦ permuted C free t x ht σ)
    simp_rw [eq]
    erw [Equiv.sum_comp (Equiv.mulRight (Tuple.sort t)) (fun σ ↦ F (List.ofFn σ)), all_orders]
    unfold F
    rw [← integral_finsetSum _ (fun l _ ↦ onList_int I hp [] l), expected_orders I hp n univ
      (by simp)]
    rfl
  constructor
  · have hu := (integrable_finsetSum univ (fun σ _ ↦ hf σ)).congr hr
    simpa [hn] using hu.const_mul (n.factorial : ℝ)⁻¹
  apply mul_left_cancel₀ hn
  calc
    _ = ∫ t, ∑ σ, f σ t ∂clocks n := by
      rw [integral_finsetSum _ (fun σ _ ↦ hf σ)]
      simp [he, Fintype.card_perm]
    _ = _ := (integral_congr_ae hr).trans (integral_const_mul _ _)

/-- A uniform upper bound for all fixed dates holds also in the timed model. -/
theorem Controller.reward_le_of_fixed_dates {B : ℝ}
    (h : ∀ d : ℕ → ℝ, General.reward I (fixedDates C free d) ≤ B) : C.reward I free ≤ B := by
  obtain ⟨hi,he⟩ := Controller.reward_eq_average I C free
  rw [he]
  exact (integral_mono hi (integrable_const B) (fun t ↦ h (statistics t))).trans
    (show (∫ _t, B ∂clocks n) ≤ B by simp)

/-- If the positional reward is constant in the dates, it equals the timed reward. -/
theorem Controller.reward_eq_of_fixed_dates {B : ℝ}
    (h : ∀ d : ℕ → ℝ, General.reward I (fixedDates C free d) = B) : C.reward I free = B := by
  rw [(Controller.reward_eq_average I C free).2]
  change (∫ t, General.reward I (fixedDates C free (statistics t)) ∂clocks n) = B
  simp [h]

/-- Extra dates cannot raise the full-information positional optimum. -/
theorem Controller.reward_le_online : C.reward I free ≤ General.online I :=
  Controller.reward_le_of_fixed_dates I C free fun d ↦
    General.reward_le_online I (fixed_admissible C free d)

/-- A controller cannot earn a negative expected reward. -/
theorem Controller.reward_nonneg : 0 ≤ C.reward I free :=
  integral_nonneg_of_ae ((ae_payoff I (C.policy free)).mono fun _ h ↦ h.1)

/-- The prophet dominates any timed controller, even with the additional free history. -/
theorem Controller.reward_le_prophet : C.reward I free ≤ General.prophet I := by
  calc
    _ ≤ ∫ z, best z.2 ∂sampleLaw I :=
      integral_mono_ae (Controller.integrable_payoff I C free) (I.finite.comp_snd (clocks n))
        ((ae_payoff I (C.policy free)).mono fun _ h ↦ h.2)
    _ = _ := by
      change (∫ z, best z.2 ∂(clocks n).prod (Measure.pi I.law)) = _
      rw [integral_fun_snd, probReal_univ, one_smul]
      rfl

/-- In the finite-support embedding every controller payoff lies between zero
and the finite prophet. -/
theorem Controller.reward_embed (J : Instance n) :
    C.reward (General.embed J) none ∈ Set.Icc 0 (prophet J) := by
  rw [← General.prophet_embed]
  exact ⟨Controller.reward_nonneg _ _ _, Controller.reward_le_prophet _ _ _⟩

/-- A fixed seed matches or exceeds the mean. The selected controller keeps
its own fixed designation and its own table. -/
theorem seed_dominated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (family : Ω → Controller n k S)
    (hi : Integrable (fun ω ↦ (family ω).reward I free) μ) :
    ∃ ω, seedReward μ family I free ≤ (family ω).reward I free :=
  exists_integral_le hi

private lemma controllers_exist (n k : ℕ) (hS : 0 < S) : Nonempty (Controller n k S) :=
  ⟨⟨∅, by simp, ⟨0, hS⟩, fun _ _ _ _ _ _ ↦ none, by intros; simp⟩⟩

/-- A positive benchmark gives a nonempty set of controller ratios bounded by one. -/
theorem controller_ratios (J : Instance n) (hp : 0 < prophet J) (k : ℕ) (hS : 0 < S) :
    let R := Set.range fun D : Controller n k S ↦ D.reward (General.embed J) none / prophet J
    R.Nonempty ∧ 1 ∈ upperBounds R ∧ 0 ∈ lowerBounds R := by
  have := controllers_exist n k hS
  refine ⟨Set.range_nonempty _, ?_, ?_⟩
  · rintro _ ⟨D, rfl⟩
    exact (div_le_one hp).mpr (D.reward_embed J).2
  · rintro _ ⟨D, rfl⟩
    exact div_nonneg (D.reward_embed J).1 hp.le

/-- A single finite witness giving a bound for every timed controller
bounds the infimum of the optimal ratios. -/
theorem memoryBound_le (hn : 0 < n) (J : Instance n) (hp : 0 < prophet J) (hS : 0 < S) {r : ℝ}
    (h : ∀ D : Controller n k S, D.reward (General.embed J) none / prophet J ≤ r) :
    memoryBound k S ≤ r := by
  unfold memoryBound
  have hb : BddBelow {x | ∃ (n : ℕ) (_ : 0 < n) (I : Instance n), 0 < prophet I ∧
      x = sSup (Set.range fun D : Controller n k S ↦
        D.reward (General.embed I) none / prophet I)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, I, hi, rfl⟩
    obtain ⟨⟨x, hx⟩, hu, hl⟩ := controller_ratios I hi k hS
    exact (hl hx).trans (le_csSup ⟨1, hu⟩ hx)
  refine (csInf_le hb ⟨n, hn, J, hp, rfl⟩).trans ?_
  apply csSup_le (controller_ratios J hp k hS).1
  rintro _ ⟨D, rfl⟩
  exact h D

end ProphetSeparation.WidthBarrier
