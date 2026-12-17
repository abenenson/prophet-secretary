module

public import ProphetSeparation.Flow
public import ProphetSeparation.Winner
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Soundness of activation windows for finite-support prophet secretary

A type with duration `x i v` triggers when it arrives with less than that much
time left. We bound the expected payment integral by the Bellman optimum directly,
using a comparison of right derivatives. This handles simultaneous switches.
-/

@[expose] public noncomputable section

namespace ProphetSeparation

open Finset Set Filter
open scoped Topology

/-- Differentiate a finite expectation from the right. -/
theorem Law.right_deriv (L : Law) {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {t : ℝ}
    (h : ∀ v ∈ L.support, HasDerivWithinAt (f v) (g v) (Ici t) t) :
    HasDerivWithinAt (fun u ↦ L.mean (fun v ↦ f v u)) (L.mean g) (Ici t) t := by
  exact HasDerivWithinAt.fun_sum fun v hv ↦ (h v hv).const_mul (L.mass v)

namespace Clock

variable {n : ℕ} (I : Instance n) (x : Fin n → ℝ → ℝ)

/-- The probability of not triggering, in remaining time, for unit-bounded durations. -/
def survival (i : Fin n) (t : ℝ) : ℝ :=
  1 - (I i).mean (fun v ↦ max (x i v - t) 0)

/-- Probability of an eligible value if this identity arrives now. -/
def rate (i : Fin n) (t : ℝ) : ℝ :=
  (I i).mean (fun v ↦ if t < x i v then 1 else 0)

/-- Other identities' joint survival. -/
def others (i : Fin n) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, survival I x j t

/-- Time integral of a survival function, up to the earlier of two endpoints. -/
def partialArea (f : ℝ → ℝ) (b t : ℝ) : ℝ := ∫ u in 0..min t b, f u

theorem survival_continuous (i : Fin n) : Continuous (survival I x i) := by
  unfold survival Law.mean
  exact continuous_const.sub (continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const))

theorem others_continuous (i : Fin n) : Continuous (others I x i) := by
  exact continuous_finsetProd _ fun j _ ↦ survival_continuous I x j

/-- Including the switch point in the inactive region gives the right derivative. -/
theorem ramp_deriv (b t : ℝ) :
    HasDerivWithinAt (fun u ↦ max (b - u) 0) (-(if t < b then 1 else 0)) (Ici t) t := by
  by_cases h : t < b
  · rw [ite_eq_left h]
    apply ((hasDerivWithinAt_id t (Ici t)).const_sub b).congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with u hu
    exact max_eq_left (sub_nonneg.mpr (le_of_lt hu))
  · rw [ite_eq_right h, neg_zero]
    apply (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_mem _ le_rfl
    intro u hu
    exact max_eq_right (sub_nonpos.mpr ((le_of_not_gt h).trans hu))

theorem survival_deriv (i : Fin n) (t : ℝ) :
    HasDerivWithinAt (survival I x i) (rate I x i t) (Ici t) t := by
  have he := (I i).right_deriv (f := fun v u ↦ max (x i v - u) 0)
    (g := fun v ↦ -(if t < x i v then 1 else 0)) (t := t)
    (fun v _ ↦ ramp_deriv _ _)
  unfold survival
  simpa only [rate, Law.mean, mul_neg, Finset.sum_neg_distrib, neg_neg]
    using he.const_sub 1

theorem partialArea_continuous {f : ℝ → ℝ} (hf : Continuous f) (b : ℝ) :
    Continuous (partialArea f b) := by
  exact (intervalIntegral.differentiable_integral_of_continuous (a := 0) hf).continuous.comp
    (continuous_id.min (continuous_const (y := b)))

theorem partialArea_deriv {f : ℝ → ℝ} (hf : Continuous f) (b t : ℝ) :
    HasDerivWithinAt (partialArea f b) (if t < b then f t else 0) (Ici t) t := by
  by_cases h : t < b
  · rw [ite_eq_left h]
    have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with u hu
    simp only [partialArea, min_eq_left (le_of_lt hu)]
  · rw [ite_eq_right h]
    apply (hasDerivWithinAt_const t (Ici t) (∫ u in 0..b, f u)).congr_of_mem _ le_rfl
    intro u hu
    simp only [partialArea, min_eq_right ((le_of_not_gt h).trans hu)]

theorem survival_ge (hx : ∀ i v, x i v ≤ 1) (i : Fin n) (t : ℝ) (ht : t ≤ 1) :
    t ≤ survival I x i t := by
  apply le_sub_comm.mpr
  calc
    _ ≤ ∑ v ∈ (I i).support, (I i).mass v * (1 - t) :=
      sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
        (max_le (sub_le_sub (hx i v) le_rfl) (sub_nonneg.mpr ht))
        ((I i).mass_nonneg v hv)
    _ = _ := by rw [← Finset.sum_mul, Law.total, one_mul]

theorem survival_one (hx : ∀ i v, x i v ≤ 1) (i : Fin n) : survival I x i 1 = 1 := by
  have he (v : ℝ) : max (x i v - 1) 0 = 0 := max_eq_right (sub_nonpos.mpr (hx i v))
  simp [survival, Law.mean, he]


/-- Rejected probability in each live state. -/
def rejected (t : ℝ) (i : Fin n) : ℝ := survival I x i t - t

/-- Integrated payment through the interval with remaining time in `[0,t]`. -/
def earned (t : ℝ) : ℝ :=
  ∑ i, (I i).mean fun v ↦ partialArea (others I x i) (x i v) t * v

/-- Average payment conditional on reaching this offer at remaining time `t`. -/
def payment (t : ℝ) (i : Fin n) : ℝ :=
  (I i).mean fun v ↦ if t < x i v then v else 0

theorem reserve_continuous : Continuous fun t ↦ reserve I t (rejected I x t) := by
  unfold reserve weight
  refine continuous_finsetSum _ fun S _ ↦ Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [factor, ite_eq_left hi]
    exact continuous_id
  · simp only [factor, ite_eq_right hi, rejected]
    exact (survival_continuous I x i).sub continuous_id

theorem reserve_deriv (t : ℝ) :
    HasDerivWithinAt (fun u ↦ reserve I u (rejected I x u))
      (flow I t (rejected I x t) (fun i ↦ rate I x i t - 1)) (Ici t) t := by
  unfold reserve flow
  refine HasDerivWithinAt.fun_sum fun S _ ↦ HasDerivWithinAt.mul_const ?_ _
  have h (i : Fin n) : HasDerivWithinAt (fun u ↦ factor u (rejected I x u) S i)
      (if i ∈ S then 1 else rate I x i t - 1) (Ici t) t := by
    by_cases hi : i ∈ S
    · simp only [factor, ite_eq_left hi]
      exact hasDerivWithinAt_id _ _
    · simp only [factor, ite_eq_right hi, rejected]
      exact (survival_deriv I x i t).sub (hasDerivWithinAt_id _ _)
  simpa only [smul_eq_mul, weight] using
    HasDerivWithinAt.fun_finsetProd (u := Finset.univ) (fun i _ ↦ h i)

theorem earned_continuous : Continuous (earned I x) := by
  unfold earned Law.mean
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun v _ ↦
    continuous_const.mul ((partialArea_continuous (others_continuous I x i) (x i v)).mul
      continuous_const)

theorem earned_deriv (t : ℝ) :
    HasDerivWithinAt (earned I x)
      (∑ i, others I x i t * payment I x t i) (Ici t) t := by
  unfold earned
  refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
  have he : others I x i t * payment I x t i =
      (I i).mean (fun v ↦ (if t < x i v then others I x i t else 0) * v) := by
    unfold payment Law.mean
    rw [Finset.mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hv : t < x i v <;> simp [hv, mul_left_comm]
  rw [he]
  exact (I i).right_deriv (f := fun v u ↦ partialArea (others I x i) (x i v) u * v)
    fun v _ ↦ (partialArea_deriv (others_continuous I x i) _ _).mul_const v

/-- The clock integral is bounded by the optimum over history-dependent policies.
No restriction on the offer laws beyond the finite-support model is used. -/
theorem earned_le_online (hx : ∀ i v, x i v ∈ Set.Icc (0 : ℝ) 1) :
    earned I x 1 ≤ online I := by
  have hu : ∀ i v, x i v ≤ 1 := fun i v ↦ (hx i v).2
  have he : rejected I x 1 = fun _ ↦ 0 := by
    funext i
    rw [rejected, survival_one I x hu, sub_self]
  have h0 : earned I x 0 ≤ reserve I 0 (rejected I x 0) := by
    have hm (i : Fin n) (v : ℝ) : min 0 (x i v) = 0 := min_eq_left (hx i v).1
    simp [earned, partialArea, hm, Law.mean, reserve_zero]
  rw [← reserve_one I, ← he]
  refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (earned_continuous I x).continuousOn (fun t _ ↦ earned_deriv I x t) h0
    (reserve_continuous I x).continuousOn (fun t _ ↦ reserve_deriv I x t) ?_ ⟨zero_le_one, le_rfl⟩
  intro t ht
  have ha (i : Fin n) : 0 ≤ rejected I x t i :=
    sub_nonneg.mpr (survival_ge I x hu i t ht.2.le)
  have hb := flow_bound I t (rejected I x t) (fun i ↦ rate I x i t - 1)
    (payment I x t) ht.1 ha (fun i S hi ↦ branch_bound I i S hi (fun v ↦ t < x i v))
  have hr (i : Fin n) : t + rejected I x t i = survival I x i t := add_sub_cancel _ _
  simpa only [hr, others] using hb

/-- Integral of the other labels' survival over an entire eligibility window. -/
def area (i : Fin n) (t : ℝ) : ℝ := ∫ u in 0..t, others I x i u

/-- A single simultaneous family of windows implements the desired conditional
probabilities as a lower bound on the finite-support online optimum. -/
theorem online_of_windows (w : Selector n) {c : ℝ}
    (hx : ∀ i v, x i v ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i v, area I x i (x i v) = c * choiceProb I w i v) :
    c * ∑ i, (I i).mean (fun v ↦ choiceProb I w i v * v) ≤ online I := by
  refine le_of_eq_of_le ?_ (earned_le_online I x hx)
  unfold earned
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold Law.mean
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have he : partialArea (others I x i) (x i v) 1 = c * choiceProb I w i v := by
    rw [partialArea, min_eq_right (hx i v).2]
    exact ha i v
  simp only [he, mul_assoc, mul_left_comm]

/-- Transfer clock feasibility for every offline selector to the finite-support benchmark. -/
theorem prophet_of_windows (hn : 0 < n) {c : ℝ}
    (h : ∀ w : Selector n, ∃ z : Fin n → ℝ → ℝ, (∀ i v, z i v ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i v, area I z i (z i v) = c * choiceProb I w i v) :
    c * prophet I ≤ online I := by
  apply prophet_of_choice I hn
  intro w
  obtain ⟨z, hz, ha⟩ := h w
  exact online_of_windows I z w hz ha

end Clock

end ProphetSeparation
