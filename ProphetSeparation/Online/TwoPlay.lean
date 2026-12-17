module

public import ProphetSeparation.Online.TwoCoins
import Mathlib.Tactic.Linarith

/-!
# A full-history policy for two laws

The comparator accepts units and ignores zeros. At the first intermediate
offer it compares the number of remaining unit labels with half the original
population. It has no information about later rare offers.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Rare
open WidthBarrier MeasureTheory Finset

variable {n m N k S : ℕ} (D : Pool n m N)

/-- Compare units still due at the first intermediate price. -/
def comparePolicy : Policy n := fun h _ v ↦
  decide (v = 1 ∨ (v = price m ∧ price m ∉ h.map Prod.snd ∧
    2 * (D.R ∩ remaining h).card < m))

theorem compare_admissible : General.Admissible (comparePolicy D) := by
  intro X _ l hl i v hv
  have hm : MeasurableSet {x | price m ∉ (General.observe l x).map Prod.snd} := by
    induction l with
    | nil => simp [General.observe]
    | cons p l ih =>
      have h := (measurableSet_eq_fun (measurable_const (a := price m))
        (hl p List.mem_cons_self)).compl
      simp only [General.observe,List.map_cons,List.mem_cons,not_or,Set.ofPred_and]
      exact h.inter (ih (fun a ha ↦ hl a (List.mem_cons_of_mem _ ha)))
  rcases isEmpty_or_nonempty X with h | hx
  · simp [Set.eq_empty_of_isEmpty]
  let x := Classical.choice hx
  simp only [comparePolicy,decide_eq_true_eq]
  simp_rw [fun y ↦ General.remaining_observe l y x]
  exact (measurableSet_eq_fun hv measurable_const).union
    ((measurableSet_eq_fun hv measurable_const).inter (hm.inter (MeasurableSet.const _)))

theorem compare_borel : TimedBorel (liftPolicy (comparePolicy D)) := by
  intro l i
  let f (j : Fin n) := (j,fun z : Sample n ↦ z.2 j)
  have hm (p) (hp : p ∈ l.map f) : Measurable p.2 := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact (measurable_pi_apply j).comp measurable_snd
  simpa [General.observe,liftPolicy,List.map_map,Function.comp_def,f] using
    compare_admissible D (l.map f) hm i (fun z : Sample n ↦ z.2 i)
      ((measurable_pi_apply i).comp measurable_snd)

abbrev comparator := liftPolicy (comparePolicy D)

variable (x v : Draw n)

private lemma play_bounds (π : TimedPolicy n) (l : List (Fin n)) (h : List (Timed n))
    (hv : valid D v) : playTimed π x v h l ∈ Set.Icc (0:ℝ) 1 := by
  induction l generalizing h with
  | nil => simp [playTimed]
  | cons i l ih =>
    rw [playTimed]
    split
    · exact hv.mem D i
    exact ih _

private lemma zero_reject (h : List (Timed n)) (i : Fin n) :
    comparator D h i (x i) 0 = false := by
  simp [comparator,liftPolicy,comparePolicy,(price_mem D.size).1.ne]

private lemma play_units (h : List (Timed n)) (l : List (Fin n))
    (hl : ∀ i ∈ l, v i = 0 ∨ v i = 1) :
    playTimed (comparator D) x v h l = if ∀ i ∈ l, v i = 0 then 0 else 1 := by
  induction l generalizing h with
  | nil => simp [playTimed]
  | cons i l ih =>
    rw [playTimed]
    rcases hl i List.mem_cons_self with e | e
    · rw [e,zero_reject,ih _ (fun j hj ↦ hl j (by simp [hj]))]
      simp [e]
    simp [comparator,liftPolicy,comparePolicy,e]

private lemma play_zeros (π : TimedPolicy n) (h : List (Timed n)) (l : List (Fin n))
    (hl : ∀ i ∈ l, v i = 0) : playTimed π x v h l = 0 := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    rw [playTimed,hl i List.mem_cons_self,ih _ (fun j hj ↦ hl j (by simp [hj]))]
    simp

private lemma unit_before (h : List (Timed n)) (l r : List (Fin n))
    (hl : ∀ i ∈ l, v i = 0 ∨ v i = 1) (he : ¬∀ i ∈ l, v i = 0) :
    playTimed (comparator D) x v h (l ++ r) = 1 := by
  induction l generalizing h with
  | nil => simp at he
  | cons i l ih =>
    rw [List.cons_append,playTimed]
    rcases hl i List.mem_cons_self with e | e
    · rw [e,zero_reject]
      exact ih _ (fun j hj ↦ hl j (by simp [hj])) (by simpa [e] using he)
    simp [comparator,liftPolicy,comparePolicy,e]

private def obs (l : List (Fin n)) := l.reverse.map fun i ↦ (i,x i,v i)

private lemma zero_before (h : List (Timed n)) (l r : List (Fin n))
    (hl : ∀ i ∈ l, v i = 0) :
    playTimed (comparator D) x v h (l ++ r) =
      playTimed (comparator D) x v (obs x v l ++ h) r := by
  induction l generalizing h with
  | nil => simp [obs]
  | cons i l ih =>
    rw [List.cons_append,playTimed,hl i List.mem_cons_self,zero_reject]
    simpa [obs,hl i List.mem_cons_self] using
      ih ((i,x i,0)::h) (fun j hj ↦ hl j (by simp [hj]))

variable (C : Controller n k S)

private lemma controller_before (h : List (Timed n)) (l r : List (Fin n))
    (hl : ∀ i ∈ l, v i = 0) :
    asReal (C.state none h).isSome * playTimed (C.policy none) x v h (l ++ r) =
      asReal (C.state none (obs x v l ++ h)).isSome *
        playTimed (C.policy none) x v (obs x v l ++ h) r := by
  induction l generalizing h with
  | nil => simp [obs]
  | cons i l ih =>
    have he : obs x v (i::l) ++ h = obs x v l ++ (i,x i,v i)::h := by simp [obs]
    rw [he,← ih _ (fun j hj ↦ hl j (by simp [hj])),List.cons_append,playTimed]
    have aux (a : Option (Fin S)) (f : Fin S → Option (Fin S)) (u : ℝ) :
        asReal a.isSome * (if (a.bind f).isNone then v i else u) =
          asReal (a.bind f).isSome * u := by
      cases a with
      | none => simp [asReal]
      | some y => cases hh : f y <;> simp [asReal,hh,hl i List.mem_cons_self]
    simp only [Controller.policy,Controller.state]
    exact aux _ _ _

private lemma sorted_split (hx : Function.Injective x) (j : Fin n) :
    ∃ l r : List (Fin n), List.ofFn (Tuple.sort x) = l ++ j :: r ∧
      prior (x j) x = l.reverse ∧ (∀ i, i ∈ l ↔ x i < x j) ∧
      (∀ i, i ∈ r ↔ x j < x i) := by
  have hall (i) := (List.mem_ofFn' (Tuple.sort x) i).mpr ((Tuple.sort x).surjective i)
  obtain ⟨l,r,he⟩ := List.append_of_mem (hall j)
  have ho : (List.ofFn (Tuple.sort x)).Pairwise (fun a b ↦ x a < x b) :=
    List.pairwise_ofFn.mpr ((Tuple.monotone_sort x).strictMono_of_injective
      (hx.comp (Tuple.sort x).injective))
  rw [he,List.pairwise_append,List.pairwise_cons] at ho
  have hl (i) (h : i ∈ l) : x i < x j := ho.2.2 i h j List.mem_cons_self
  have hr (i) (h : i ∈ r) : x j < x i := ho.2.1.1 i h
  have hp : l.filter (fun i ↦ decide (x i < x j)) = l :=
    List.filter_eq_self.mpr fun i h ↦ decide_eq_true (hl i h)
  have hq : r.filter (fun i ↦ decide (x i < x j)) = [] :=
    List.filter_eq_nil_iff.mpr fun i h ↦ by simp [(hr i h).le]
  refine ⟨l,r,he,by simp [prior,he,hp,hq],fun i ↦ ⟨hl i,?_⟩,fun i ↦ ⟨hr i,?_⟩⟩
  all_goals
    have ha := hall i
    rw [he,List.mem_append,List.mem_cons] at ha
    rcases ha with ha | rfl | ha <;> first | exact fun _ ↦ ha | simp | grind

private lemma remaining_iff (h : History n) (i : Fin n) :
    i ∈ remaining h ↔ i ∉ h.map Prod.fst := by
  induction h with
  | nil => simp [remaining]
  | cons a h ih => simp [remaining,ih]

/-- On a prefix of failures the controller sees just this mark vector up
to and including j. The live rejection test is zero if already stopped. -/
def planted (m : ℕ) (j : Fin n) : Draw n := fun i ↦ if i = j then price m else 0

def later (D : Pool n m N) (x : Draw n) (j : Fin n) :=
  pendingSet (x j) D.R x

def early (D : Pool n m N) (x : Draw n) (j : Fin n) := D.R \ later D x j

/-- Rejection by the comparator minus rejection by the live controller. -/
def delta (D : Pool n m N) (C : Controller n k S) (x : Draw n) (j : Fin n) : ℝ :=
  (if 2*(later D x j).card < m then 0 else 1) -
    disagreement C none j true x (planted m j)

def solo (D : Pool n m N) (j : Fin n) (v : Draw n) : Prop :=
  v j ≠ 0 ∧ ∀ i ∈ D.B.erase j, v i = 0

def singleGain (D : Pool n m N) (C : Controller n k S) (x : Draw n) (j : Fin n)
    (v : Draw n) :=
  delta D C x j * ((1-price m) * event {j} (D.B.erase j ∪ early D x j) v -
    event {j} (D.B.erase j ∪ D.R) v)

private lemma single_event (A : Finset (Fin n)) (j : Fin n) :
    event {j} (D.B.erase j ∪ A) v = 1 ↔ solo D j v ∧ ∀ i ∈ A, v i = 0 := by
  simp only [event,solo,Finset.forall_mem_union]
  simp [and_assoc]

private lemma single_zero {j : Fin n} (h : ¬solo D j v) : singleGain D C x j v = 0 := by
  have he (A : Finset (Fin n)) : event {j} (D.B.erase j ∪ A) v = 0 := by
    have hn := mt (single_event D v A j).mp (fun h' ↦ h h'.1)
    unfold event at *
    split <;> simp_all
  simp [singleGain,he]

private lemma compare_at (l : List (Fin n)) (j : Fin n)
    (hl : ∀ i, i ∈ l ↔ x i < x j) (hz : ∀ i ∈ l, v i = 0)
    (hj : j ∉ D.R) (hx : Function.Injective x) (hv : v j = price m) :
    comparator D (obs x v l) j (x j) (v j) = decide (2*(later D x j).card < m) := by
  let h := (obs x v l).map fun p ↦ (p.1,p.2.2)
  have he : D.R ∩ remaining h = later D x j := by
    ext i
    simp [remaining_iff,h,obs,Function.comp_def,hl,later,pendingSet]
    intro hi
    have hn : x i ≠ x j := hx.ne (fun e ↦ hj (e ▸ hi))
    exact ⟨fun h ↦ lt_of_le_of_ne h hn.symm,fun h ↦ h.le⟩
  have hn : price m ∉ h.map Prod.snd := by
    simp [h,obs,Function.comp_def]
    intro i hi
    exact (hz _ hi).trans_ne (price_mem D.size).1.ne
  change decide (v j = 1 ∨ v j = price m ∧ price m ∉ h.map Prod.snd ∧
    2*(D.R ∩ remaining h).card < m) = _
  simp [hv,hn,he,(price_mem D.size).2.ne]

private lemma control_at (l r : List (Fin n)) (j : Fin n)
    (hp : prior (x j) x = l.reverse) (hl : ∀ i, i ∈ l ↔ x i < x j)
    (hz : ∀ i ∈ l, v i = 0) (hj : v j = price m) (hv : valid D v) :
    let f := disagreement C none j true x (planted m j)
    let w : ℝ := if ∀ i ∈ r, v i = 0 then 0 else 1
    playTimed (C.policy none) x v [] (l ++ j::r) ≤ price m + f*(w-price m) := by
  have he : history (x j) (planted m j) x = obs x v l := by
    rw [history,hp,obs]
    refine List.map_congr_left fun i hi ↦ ?_
    have hi' := List.mem_reverse.mp hi
    have hn : i ≠ j := fun e ↦ ((hl _).mp hi').ne (congrArg x e)
    simp [planted,hn,hz _ hi']
  let H := obs x v l
  have hb := controller_before x v C [] l (j::r) hz
  simp only [Controller.state,Option.isSome_some,asReal,ite_true,one_mul,List.append_nil] at hb
  let H' := (j,x j,v j)::H
  have hr : playTimed (C.policy none) x v H' r ≤ if ∀ i ∈ r, v i = 0 then 0 else 1 := by
    split
    next h => exact (play_zeros x v _ _ _ h).le
    exact (play_bounds D x v _ _ _ hv).2
  rw [hb,playTimed]
  simp only [disagreement,he,show planted m j j = v j by simp [planted,hj]]
  by_cases hs : (C.state none H).isSome
  · cases ht : C.policy none H j (x j) (v j) <;> simp [H,H'] at ht hr hs
    all_goals simp [hs]; linarith
  simp [H] at hs
  simp [hs,(price_mem D.size).1.le]

private lemma solo_path (hx : Function.Injective x) (hv : valid D v) (j : Fin n)
    (hj : j ∈ D.B) (h : solo D j v) :
    singleGain D C x j v ≤ payoff (comparator D) (x,v) - payoff (C.policy none) (x,v) := by
  obtain ⟨l,r,he,hp,hl,hr⟩ := sorted_split x hx j
  have hn := (rare_iff D j).mp hj
  have hvj : v j = price m := by simpa [hn] using (hv j).resolve_left h.1
  have hh (i : Fin n) (hi : i ≠ j) : v i = 0 ∨ v i = 1 := by
    by_cases hu : i ∈ D.R
    · simpa [hu] using hv i
    exact Or.inl (h.2 _ (mem_erase.mpr ⟨hi,(rare_iff D i).mpr hu⟩))
  have hu (i : Fin n) (hi : i ∈ l) : v i = 0 ∨ v i = 1 :=
    hh i (fun e ↦ ((hl _).mp hi).ne (congrArg x e))
  have hw (i : Fin n) (hi : i ∈ r) : v i = 0 ∨ v i = 1 :=
    hh i (fun e ↦ ((hr _).mp hi).ne (congrArg x e.symm))
  have hzero (i : Fin n) (hi : i ≠ j) (hi' : i ∉ D.R) : v i = 0 :=
    h.2 _ (mem_erase.mpr ⟨hi,(rare_iff D i).mpr hi'⟩)
  have hE : (∀ i ∈ early D x j, v i = 0) ↔ ∀ i ∈ l, v i = 0 := by
    constructor
    · intro hz i hi
      have ht := (hl i).mp hi
      by_cases ha : i ∈ D.R
      · exact hz i (by simp [early,later,pendingSet,ha,ht.not_gt])
      exact hzero i (fun e ↦ ht.ne (congrArg x e)) ha
    intro hz i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    have ht : x i ≠ x j := hx.ne (fun e ↦ hn (e ▸ ha))
    apply hz _ ((hl i).mpr _)
    exact lt_of_le_of_ne (le_of_not_gt fun e ↦ hb (mem_filter.mpr ⟨ha,e⟩)) ht
  simp only [payoff,he]
  by_cases hz : ∀ i ∈ l, v i = 0
  · have hR : (∀ i ∈ D.R, v i = 0) ↔ ∀ i ∈ r, v i = 0 := by
      constructor
      · intro ha i hi
        by_cases hb : i ∈ D.R
        · exact ha i hb
        exact hzero i (fun e ↦ ((hr _).mp hi).ne (congrArg x e.symm)) hb
      intro ha i hi
      rcases lt_or_gt_of_ne (hx.ne (show i ≠ j from fun e ↦ hn (e ▸ hi))) with ht | ht
      · exact hz _ ((hl _).mpr ht)
      · exact ha _ ((hr _).mpr ht)
    have he' := (single_event D v _ j).mpr ⟨h,hE.mpr hz⟩
    have hr' : event {j} (D.B.erase j ∪ D.R) v = if ∀ i ∈ r, v i = 0 then 1 else 0 := by
      split
      next ht => exact (single_event D v _ j).mpr ⟨h,hR.mpr ht⟩
      next ht =>
        have hc := mt (single_event D v D.R j).mp (fun e ↦ ht (hR.mp e.2))
        unfold event at hc ⊢
        split <;> simp_all
    have hc := control_at D x v C l r j hp hl hz hvj hv
    rw [zero_before D x v [] l _ hz,List.append_nil,playTimed,
      compare_at D x v l j hl hz hn hx hvj,play_units D x v _ _ hw,hvj,
      singleGain,he',hr',delta]
    simp only [decide_eq_true_eq,mul_one] at *
    split_ifs at hc ⊢ <;> linarith
  have h0 (A : Finset (Fin n)) (ha : early D x j ⊆ A) : event {j} (D.B.erase j ∪ A) v = 0 := by
    have hc := mt (single_event D v A j).mp
      (fun e ↦ hz (hE.mp fun i hi ↦ e.2 i (ha hi)))
    unfold event at hc ⊢
    split <;> simp_all
  rw [unit_before D x v [] l _ hu hz,singleGain,h0 _ (Subset.refl _),
    h0 _ sdiff_subset,mul_zero,sub_zero,mul_zero]
  exact sub_nonneg.mpr (play_bounds D x v _ _ _ hv).2

/-- Count ordered pairs, dividing by two to charge each pair once. -/
def pairs (D : Pool n m N) (v : Draw n) :=
  (∑ j ∈ D.B, ∑ i ∈ D.B.erase j, event {j,i} ∅ v) / 2

private lemma pair_row (j : Fin n) :
    0 ≤ ∑ i ∈ D.B.erase j, event {j,i} ∅ v :=
  sum_nonneg fun _ _ ↦ by unfold event; split <;> norm_num

private lemma two_hits {i j : Fin n} (hi : i ∈ D.B) (hj : j ∈ D.B) (hne : i ≠ j)
    (ha : v i ≠ 0) (hb : v j ≠ 0) : 1 ≤ pairs D v := by
  have hrow (a b : Fin n) (h : b ∈ D.B.erase a) (u : v a ≠ 0) (w : v b ≠ 0) :
      1 ≤ ∑ i ∈ D.B.erase a, event {a,i} ∅ v := by
    refine le_trans ?_ (single_le_sum (f := fun i ↦ event {a,i} ∅ v)
      (fun i _ ↦ by unfold event; split <;> norm_num) h)
    simp [event,u,w]
  unfold pairs
  rw [← add_sum_erase _ _ hi]
  have h₁ := hrow i j (mem_erase.mpr ⟨hne.symm,hj⟩) ha hb
  have h₂ := (hrow j i (mem_erase.mpr ⟨hne,hi⟩) hb ha).trans
    (single_le_sum (f := fun a ↦ ∑ b ∈ D.B.erase a, event {a,b} ∅ v)
      (fun a _ ↦ pair_row D v a) (mem_erase.mpr ⟨hne.symm,hj⟩ : j ∈ D.B.erase i))
  linarith

/-- Compare pathwise with a single admissible full-history rule. A singleton
contributes its signed gain. With no rare successes the rule gets the maximum,
and with multiple successes the number of pairs covers a possible loss of one. -/
theorem path_bound (hx : Function.Injective x) (hv : valid D v) :
    (∑ j ∈ D.B, singleGain D C x j v) - pairs D v ≤
      payoff (comparator D) (x,v) - payoff (C.policy none) (x,v) := by
  have h0 : 0 ≤ pairs D v := div_nonneg (sum_nonneg fun j _ ↦ pair_row D v j) (by norm_num)
  by_cases h : ∃ j ∈ D.B, solo D j v
  · obtain ⟨j,hj,hs⟩ := h
    rw [sum_eq_single_of_mem j hj]
    · exact (sub_le_self _ h0).trans (solo_path D x v C hx hv j hj hs)
    intro i hi hne
    exact single_zero D x v C fun he ↦ he.1 (hs.2 i (mem_erase.mpr ⟨hne,hi⟩))
  rw [sum_eq_zero fun i hi ↦ single_zero D x v C (fun he ↦ h ⟨i,hi,he⟩)]
  by_cases ha : ∀ j ∈ D.B, v j = 0
  · have hu (i : Fin n) : v i = 0 ∨ v i = 1 := by
      by_cases hi : i ∈ D.R
      · simpa [hi] using hv i
      exact Or.inl (ha i ((rare_iff D i).mpr hi))
    refine (sub_le_self _ h0).trans (sub_nonneg.mpr ?_)
    simp only [payoff]
    rw [play_units D x v _ _ (fun i _ ↦ hu i)]
    split
    next hz => exact (play_zeros x v _ _ _ hz).le
    exact (play_bounds D x v _ _ _ hv).2
  push Not at ha
  obtain ⟨j,hj,hu⟩ := ha
  have hn : ¬∀ i ∈ D.B.erase j, v i = 0 := fun hh ↦ h ⟨j,hj,hu,hh⟩
  push Not at hn
  obtain ⟨i,hi,hw⟩ := hn
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  refine sub_le_sub ?_ ?_
  · exact (play_bounds D x v _ _ _ hv).1
  exact (play_bounds D x v _ _ _ hv).2.trans (two_hits D v hi hj hne hw hu)

end ProphetSeparation.Online.Rare
