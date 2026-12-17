module

public import ProphetSeparation.WidthBarrier.Orbit
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith

/-!
# The hybrid performance identity

Compare switching from the controller to the reference just before an arrival
and just after it. On survival the hybrids have identical histories. Their
difference uses the reference continuation following rejection, even when
the reference would have stopped earlier.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Finset
variable {n k S : ℕ} (C : Controller n k S) (free : Option (Fin n)) (π : TimedPolicy n)

/-- A realization of the date and value vectors. -/
abbrev Sample (n : ℕ) := Draw n × Draw n

/-- The reference accepts on a measurable event at every fixed list of labels. -/
def TimedBorel : Prop :=
  ∀ (l : List (Fin n)) (i : Fin n),
    MeasurableSet {z : Sample n | π (l.map fun a ↦ (a,z.1 a,z.2 a)) i (z.1 i) (z.2 i)}

/-- Indicators viewed as real numbers. -/
def asReal (b : Bool) : ℝ := if b then 1 else 0

/-- The signed change of decision, zero on previously stopped paths. -/
def changeAt (j : Fin n) (z : Sample n) : ℝ :=
  let h := history (z.1 j) z.2 z.1
  asReal (C.state free h).isSome *
    (asReal (C.policy free h j (z.1 j) (z.2 j)) - asReal (π h j (z.1 j) (z.2 j)))

/-- Reference payout on this sample starting *after* the current observation,
including that observation in the rejected history. -/
def following (j : Fin n) (z : Sample n) :=
  playTimed π z.1 z.2 ((j,z.1 j,z.2 j) :: history (z.1 j) z.2 z.1)
    ((List.ofFn (Tuple.sort z.1)).filter fun i ↦ decide (z.1 j < z.1 i))


private lemma split_order (x : Draw n) (hx : Function.Injective x)
    (l : List (Fin n)) (i : Fin n) (r : List (Fin n))
    (he : List.ofFn (Tuple.sort x) = l ++ i :: r) :
    prior (x i) x = l.reverse ∧
    ((List.ofFn (Tuple.sort x)).filter fun j ↦ decide (x i < x j)) = r := by
  have ho : (List.ofFn (Tuple.sort x)).Pairwise (fun a b ↦ x a < x b) :=
    List.pairwise_ofFn.mpr ((Tuple.monotone_sort x).strictMono_of_injective
      (hx.comp (Tuple.sort x).injective))
  rw [he, List.pairwise_append, List.pairwise_cons] at ho
  have hl (j) (hj : j ∈ l) : x j < x i := ho.2.2 j hj i List.mem_cons_self
  have hr (j) (hj : j ∈ r) : x i < x j := ho.2.1.1 j hj
  have h1 : (l.filter fun j ↦ decide (x j < x i)) = l :=
    List.filter_eq_self.mpr fun j hj ↦ decide_eq_true (hl j hj)
  have h2 : (l.filter fun j ↦ decide (x i < x j)) = [] :=
    List.filter_eq_nil_iff.mpr fun j hj ↦ by simp [(hl j hj).le]
  have h3 : (r.filter fun j ↦ decide (x i < x j)) = r :=
    List.filter_eq_self.mpr fun j hj ↦ decide_eq_true (hr j hj)
  have h4 : (r.filter fun j ↦ decide (x j < x i)) = [] :=
    List.filter_eq_nil_iff.mpr fun j hj ↦ by simp [(hr j hj).le]
  simp [prior, he, List.filter_append, h1, h2, h3, h4]

private lemma local_gain (h : List (Timed n)) (i : Fin n) (t v u w : ℝ) :
    asReal (C.state free h).isSome *
      ((if C.policy free h i t v then v else u) - (if π h i t v then v else w)) =
    asReal (C.state free h).isSome * (asReal (C.policy free h i t v) - asReal (π h i t v)) *
      (v - w) + asReal (C.state free ((i,t,v) :: h)).isSome * (u - w) := by
  unfold Controller.policy asReal
  rw [Controller.state]
  cases C.state free h with
  | none => simp
  | some y =>
    cases he : C.step h.length y (record (visible C free) h) i t v <;>
      cases π h i t v <;> simp [he]

private lemma telescope (z : Sample n) (hz : Function.Injective z.1)
    (l r : List (Fin n)) (he : List.ofFn (Tuple.sort z.1) = l ++ r) :
    let h := l.reverse.map fun i ↦ (i, z.1 i, z.2 i)
    asReal (C.state free h).isSome *
      (playTimed (C.policy free) z.1 z.2 h r - playTimed π z.1 z.2 h r) =
      (r.map fun i ↦ changeAt C free π i z * (z.2 i - following π i z)).sum := by
  induction r generalizing l with
  | nil => simp [playTimed]
  | cons i r ih =>
    obtain ⟨hl,hr⟩ := split_order z.1 hz l i r he
    have h := ih (l ++ [i]) (by simpa using he)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons] at h
    dsimp only
    rw [playTimed, playTimed, local_gain, h, List.map_cons, List.sum_cons]
    simp only [changeAt, following, history, hl, hr]

/-- On distinct dates, the realized reward gap telescopes over labels. -/
theorem hybrid_path (z : Sample n) (hz : Function.Injective z.1) :
    payoff (C.policy free) z - payoff π z =
      ∑ i, changeAt C free π i z * (z.2 i - following π i z) := by
  have h : univ = (List.ofFn (Tuple.sort z.1)).toFinset := by
    ext i
    exact iff_of_true (mem_univ _) (List.mem_toFinset.mpr
      ((List.mem_ofFn' _ i).mpr ((Tuple.sort z.1).surjective i)))
  rw [h, List.sum_toFinset _ (List.nodup_ofFn.mpr (Tuple.sort z.1).injective)]
  simpa [Controller.state, asReal, payoff] using
    telescope C free π z hz [] _ (List.nil_append _).symm

/-- The information available at a decision consists of the full revealed
history and the current observation. Every event must also be measurable
in the original experiment. -/
@[instance_reducible] def revealed (j : Fin n) : MeasurableSpace (Sample n) where
  MeasurableSet' s := MeasurableSet s ∧ ∀ z w : Sample n,
    history (z.1 j) z.2 z.1 = history (w.1 j) w.2 w.1 →
    z.1 j = w.1 j → z.2 j = w.2 j → (z ∈ s ↔ w ∈ s)
  measurableSet_empty := ⟨MeasurableSet.empty, by simp⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun z w h e a ↦ not_congr (hs.2 z w h e a)⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun i ↦ (hf i).1, by
    intro z w h e a
    simp only [Set.mem_iUnion]
    exact exists_congr fun i ↦ (hf i).2 z w h e a⟩

theorem revealed_le (j : Fin n) : revealed j ≤ (inferInstance : MeasurableSpace (Sample n)) :=
  fun _ h ↦ h.1

private lemma measurable_change (hπ : TimedBorel π) (j : Fin n) :
    Measurable (changeAt C free π j) := by
  let h (z : Sample n) := history (z.1 j) z.2 z.1
  have h1 : MeasurableSet {z | C.state free (h z) = none} :=
    prior_event j (fun l z ↦ C.state free (l.map fun i ↦ (i,z.1 i,z.2 i)) = none)
      (fun l ↦ Controller.state_event C free l none)
  have h2 : MeasurableSet {z | C.state free ((j,z.1 j,z.2 j) :: h z) = none} :=
    prior_event j (fun l z ↦ C.state free ((j :: l).map fun i ↦ (i,z.1 i,z.2 i)) = none)
      (fun l ↦ Controller.state_event C free (j :: l) none)
  have h3 : MeasurableSet {z | π (h z) j (z.1 j) (z.2 j)} :=
    prior_event j (fun l z ↦ π (l.map fun i ↦ (i,z.1 i,z.2 i)) j (z.1 j) (z.2 j))
      (fun l ↦ hπ l j)
  unfold changeAt
  simp only [asReal, Controller.policy, Option.isSome_iff_ne_none,
    Option.isNone_iff_eq_none]
  exact (Measurable.ite h1.compl measurable_const measurable_const).mul
    ((Measurable.ite h2 measurable_const measurable_const).sub
      (Measurable.ite h3 measurable_const measurable_const))

theorem change_revealed (hπ : TimedBorel π) (j : Fin n) :
    Measurable[revealed j] (changeAt C free π j) := by
  intro s hs
  refine ⟨measurable_change C free π hπ j hs, ?_⟩
  intro z w h e a
  simp only [Set.mem_preimage, changeAt]
  rw [h, e, a]

private lemma play_meas (hπ : TimedBorel π) (l h : List (Fin n)) :
    Measurable fun z : Sample n ↦ playTimed π z.1 z.2
      (h.map fun i ↦ (i,z.1 i,z.2 i)) l := by
  induction l generalizing h with
  | nil => exact measurable_const
  | cons i l ih =>
    exact Measurable.ite (hπ h i) ((measurable_pi_apply i).comp measurable_snd) (ih (i :: h))

private lemma sorted_event (p : List (Fin n) → Sample n → Prop)
    (hp : ∀ l, MeasurableSet {z | p l z}) :
    MeasurableSet {z | p (List.ofFn (Tuple.sort z.1)) z} := by
  have he : {z | p (List.ofFn (Tuple.sort z.1)) z} = ⋃ σ : Equiv.Perm (Fin n),
      {z : Sample n | σ = Tuple.sort z.1} ∩ {z | p (List.ofFn σ) z} := by ext; simp
  rw [he]
  exact MeasurableSet.iUnion fun σ ↦ (measurable_fst (sort_event σ)).inter (hp _)

private lemma later_event (j : Fin n) (p : List (Fin n) → Sample n → Prop)
    (hp : ∀ l, MeasurableSet {z | p l z}) (l : List (Fin n)) :
    MeasurableSet {z | p (l.filter fun i ↦ decide (z.1 j < z.1 i)) z} := by
  induction l generalizing p with
  | nil => exact hp []
  | cons i l ih =>
    have he : MeasurableSet {z : Sample n | z.1 j < z.1 i} :=
      measurableSet_lt ((measurable_pi_apply j).comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_fst)
    convert (he.inter (ih (fun u ↦ p (i :: u)) (fun u ↦ hp (i :: u)))).union
      (he.compl.inter (ih p hp)) using 1
    ext z
    by_cases h : z.1 j < z.1 i <;> simp [h]

private lemma following_meas (hπ : TimedBorel π) (j : Fin n) :
    Measurable (following π j) := by
  intro s hs
  let f (h l : List (Fin n)) (z : Sample n) :=
    playTimed π z.1 z.2 ((j :: h).map fun i ↦ (i,z.1 i,z.2 i)) l ∈ s
  refine prior_event j (fun h z ↦ f h
    ((List.ofFn (Tuple.sort z.1)).filter fun i ↦ decide (z.1 j < z.1 i)) z) ?_
  intro h
  exact sorted_event (fun l z ↦ f h (l.filter fun i ↦ decide (z.1 j < z.1 i)) z)
    (later_event j (f h) fun l ↦ play_meas π hπ l (j :: h) hs)


private lemma payout (z : Sample n) (h : List (Timed n)) (l : List (Fin n)) :
    playTimed π z.1 z.2 h l = 0 ∨ ∃ i, playTimed π z.1 z.2 h l = z.2 i := by
  induction l generalizing h with
  | nil => exact Or.inl rfl
  | cons i l ih =>
    rw [playTimed]
    split
    · exact Or.inr ⟨i,rfl⟩
    exact ih _

variable (I : General.Instance n)

instance : IsProbabilityMeasure (sampleLaw I) :=
  inferInstanceAs (IsProbabilityMeasure ((dates n).prod (Measure.pi I.law)))

private lemma integrable_choice {f : Sample n → ℝ} (hm : Measurable f)
    (hf : ∀ z, f z = 0 ∨ ∃ i, f z = z.2 i) : Integrable f (sampleLaw I) := by
  have hb : Integrable (fun z : Sample n ↦ best z.2) (sampleLaw I) := I.finite.comp_snd (dates n)
  refine hb.norm.mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (General.ae_nonneg I)] with z hz
  rcases hf z with h | ⟨i,h⟩
  · simp [h]
  rw [h, Real.norm_of_nonneg (hz i)]
  exact (General.le_best _ _).trans (le_abs_self _)

theorem following_integrable (hπ : TimedBorel π) (j : Fin n) :
    Integrable (following π j) (sampleLaw I) :=
  integrable_choice I (following_meas π hπ j) (fun z ↦ payout π z _ _)

theorem payoff_integrable (hπ : TimedBorel π) : Integrable (payoff π) (sampleLaw I) := by
  refine integrable_choice I ?_ fun z ↦ payout π z _ _
  intro s hs
  exact sorted_event (fun l z ↦ playTimed π z.1 z.2 [] l ∈ s)
    (fun l ↦ play_meas π hπ l [] hs)

/-- The reference value of rejecting label j, conditional on the revealed
past and current observation. This excludes any past payments. -/
def continuation (j : Fin n) : Sample n → ℝ :=
  (sampleLaw I)[following π j | revealed j]

private lemma weighted (hπ : TimedBorel π) (j : Fin n) {f : Sample n → ℝ}
    (hf : Integrable f (sampleLaw I)) :
    Integrable (fun z ↦ changeAt C free π j z * f z) (sampleLaw I) := by
  refine hf.bdd_mul (measurable_change C free π hπ j).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun z ↦ ?_)
  simp only [changeAt, asReal]
  split_ifs <;> norm_num

private lemma current_int (j : Fin n) :
    Integrable (fun z : Sample n ↦ z.2 j) (sampleLaw I) :=
  integrable_choice I ((measurable_pi_apply j).comp measurable_snd)
    (fun _ ↦ Or.inr ⟨j,rfl⟩)

/-- Each label's conditional performance term is integrable. -/
theorem performance_integrable (hπ : TimedBorel π) (j : Fin n) :
    Integrable (fun z ↦ changeAt C free π j z * (z.2 j - continuation π I j z)) (sampleLaw I) :=
  weighted C free π I hπ j ((current_int I j).sub
    (show Integrable (continuation π I j) (sampleLaw I) from integrable_condExp))

private lemma exchange_future (hπ : TimedBorel π) (j : Fin n) :
    (∫ z, changeAt C free π j z * (z.2 j - following π j z) ∂sampleLaw I) =
      ∫ z, changeAt C free π j z * (z.2 j - continuation π I j z) ∂sampleLaw I := by
  have hu := weighted C free π I hπ j (current_int I j)
  have hv := weighted C free π I hπ j (following_integrable π I hπ j)
  have hw := weighted C free π I hπ j
    (show Integrable (continuation π I j) (sampleLaw I) from integrable_condExp)
  simp_rw [mul_sub]
  rw [integral_sub hu hv, integral_sub hu hw]
  congr 1
  have he := condExp_mul_of_stronglyMeasurable_left
    (change_revealed C free π hπ j).stronglyMeasurable
    (g := following π j) hv (following_integrable π I hπ j)
  exact (integral_condExp (revealed_le j)).symm.trans (integral_congr_ae he)

/-- Expected performance difference indexed by label. The term for each
label uses the controller's survival and the change of stop decision, times
the difference between the current value and the reference continuation. -/
theorem performance_identity (hπ : TimedBorel π) :
    C.reward I free - timedReward I π =
      ∑ j, ∫ z, changeAt C free π j z * (z.2 j - continuation π I j z) ∂sampleLaw I := by
  have h : ∀ᵐ z ∂sampleLaw I, Function.Injective z.1 :=
    Measure.quasiMeasurePreserving_fst.ae distinct_dates
  unfold Controller.reward timedReward
  rw [← integral_sub (Controller.integrable_payoff I C free) (payoff_integrable π I hπ),
    integral_congr_ae (h.mono fun z hz ↦ hybrid_path C free π z hz)]
  erw [integral_finsetSum _ (fun j _ ↦ weighted C free π I hπ j
      ((current_int I j).sub (following_integrable π I hπ j)))]
  exact sum_congr rfl fun j _ ↦ exchange_future C free π I hπ j


/-- On bounded instances the continuation is almost surely between zero
and the maximum possible payment. -/
theorem continuation_bounds (hπ : TimedBorel π) (j : Fin n) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ i, ∀ᵐ x ∂I.law i, x ≤ b) :
    ∀ᵐ z ∂sampleLaw I, continuation π I j z ∈ Set.Icc 0 b := by
  have hu : ∀ᵐ v ∂Measure.pi I.law, ∀ i, v i ≤ b :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval I.law i).quasiMeasurePreserving.ae (hx i)
  have h : ∀ᵐ z ∂sampleLaw I, following π j z ∈ Set.Icc 0 b := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hu,
      Measure.quasiMeasurePreserving_snd.ae (General.ae_nonneg I)] with z h1 h2
    have he : following π j z = 0 ∨ ∃ i, following π j z = z.2 i := payout π z _ _
    rcases he with he | ⟨i,he⟩
    · rw [he]; exact ⟨le_rfl,hb⟩
    rw [he]; exact ⟨h2 i,h1 i⟩
  have hl : 0 ≤ᵐ[sampleLaw I] continuation π I j := condExp_nonneg (h.mono fun _ a ↦ a.1)
  have hr := condExp_mono (m := revealed j) (following_integrable π I hπ j)
    (integrable_const b) (h.mono fun _ a ↦ a.2)
  rw [condExp_const (revealed_le j)] at hr
  exact hl.and hr

/-- Zeros and prizes give nonpositive contributions when the reference rejects
zeros and accepts prizes. -/
theorem endpoints_nonpos (hπ : TimedBorel π) (j : Fin n) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ i, ∀ᵐ x ∂I.law i, x ≤ b)
    (hz : ∀ h t, π h j t 0 = false) (hp : ∀ h t, π h j t b = true) :
    ∀ᵐ z ∂sampleLaw I, z.2 j = 0 ∨ z.2 j = b →
      changeAt C free π j z * (z.2 j - continuation π I j z) ≤ 0 := by
  filter_upwards [continuation_bounds π I hπ j hb hx] with z he
  intro hv
  have hn (b : Bool) : 0 ≤ asReal b := by cases b <;> simp [asReal]
  have hl (b : Bool) : asReal b ≤ 1 := by cases b <;> simp [asReal]
  simp only [changeAt]
  rcases hv with h | h
  · rw [h, hz, show asReal false = 0 by rfl, sub_zero, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hn _) (hn _)) (neg_nonpos.mpr he.1)
  rw [h, hp, show asReal true = 1 by rfl]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (hn _) (sub_nonpos.mpr (hl _))) (sub_nonneg.mpr he.2)

/-- It suffices to integrate the performance terms over positive ordinary
observations. Here b is the prize value and bounds all offers. -/
theorem ordinary_performance (hπ : TimedBorel π) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ i, ∀ᵐ x ∂I.law i, x ≤ b)
    (hz : ∀ h j t, π h j t 0 = false) (hp : ∀ h j t, π h j t b = true) :
    C.reward I free - timedReward I π ≤
      ∑ j, ∫ z in {z : Sample n | z.2 j ∈ Set.Ioo 0 b},
        changeAt C free π j z * (z.2 j - continuation π I j z) ∂sampleLaw I := by
  rw [performance_identity C free π I hπ]
  refine sum_le_sum fun j _ ↦ ?_
  have hi := performance_integrable C free π I hπ j
  have hs : MeasurableSet {z : Sample n | z.2 j ∈ Set.Ioo 0 b} :=
    ((measurable_pi_apply j).comp measurable_snd) measurableSet_Ioo
  rw [← integral_indicator hs]
  refine integral_mono_ae hi (hi.indicator hs) ?_
  have hu : ∀ᵐ v ∂Measure.pi I.law, v j ≤ b :=
    (measurePreserving_eval I.law j).quasiMeasurePreserving.ae (hx j)
  filter_upwards [endpoints_nonpos C free π I hπ j hb hx (fun h ↦ hz h j) (fun h ↦ hp h j),
    Measure.quasiMeasurePreserving_snd.ae hu,
    Measure.quasiMeasurePreserving_snd.ae (General.ae_nonneg I)] with z he h1 h2
  by_cases h : z ∈ {y : Sample n | y.2 j ∈ Set.Ioo 0 b}
  · rw [Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem h]
  apply he
  exact or_iff_not_imp_left.mpr fun a ↦
    h1.eq_or_lt.resolve_right fun u ↦ h ⟨lt_of_le_of_ne (h2 j) (Ne.symm a),u⟩

/-- Total mass of positive ordinary observations. Outside the distinguished
label, a positive ordinary value requires a nonempty Poisson draw with the
given intensity. A prize upgrade cannot increase this probability. -/
theorem ordinary_mass (s : Fin n) (b : ℝ) (rate : Fin n → ℝ)
    (h : ∀ i ≠ s, (I.law i).real (Set.Ioo 0 b) ≤ 1 - Real.exp (-rate i)) :
    ∑ i, (I.law i).real (Set.Ioo 0 b) ≤ 1 + ∑ i ∈ univ.erase s, rate i := by
  rw [← add_sum_erase _ _ (mem_univ s)]
  refine add_le_add ?_ (sum_le_sum fun i hi ↦ ?_)
  · exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  · exact (h i (mem_erase.mp hi).1).trans (by linarith [Real.add_one_le_exp (-rate i)])

end ProphetSeparation.WidthBarrier
