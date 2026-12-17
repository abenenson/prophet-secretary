module

public import ProphetSeparation.Calibration.Scalar
public import ProphetSeparation.Calibration.ShapeResult
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching a decreasing curve by an exponential of the same mean

The divided difference of the exponential is continuous even at zero.
The first two integrals of the matching curve therefore use a single
formula, including constant survival.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Moment

open Set Quadratic Shape intervalIntegral

/-- Integral on the unit score interval. -/
def mean (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, f x

/-- Exponential of constant log slope, normalized at the right endpoint. -/
def model (k x : ℝ) : ℝ := Real.exp (k * (1 - x))

variable {j k : ℝ}

theorem dslope_mul (k : ℝ) : k * dslope Real.exp 0 k = Real.exp k - 1 := by
  rcases eq_or_ne k 0 with rfl | h
  · simp
  rw [dslope_of_ne _ h, slope_def_field, Real.exp_zero, sub_zero, mul_div_cancel₀ _ h]

theorem parameter (hj : 1 ≤ j) (hu : j ≤ 37 / 20) :
    ∃ k : ℝ, 0 ≤ k ∧ k * j = Real.exp k - 1 ∧ (k = 0 → j = 1) := by
  have h₀ : dslope Real.exp 0 0 = 1 := by
    rw [dslope_same, (Real.hasDerivAt_exp _).deriv, Real.exp_zero]
  have hc : ContinuousOn (dslope Real.exp 0) univ :=
    (continuousOn_dslope (by simp)).mpr
      ⟨Real.continuous_exp.continuousOn, (Real.hasDerivAt_exp _).differentiableAt⟩
  have ht : j ≤ dslope Real.exp 0 2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [dslope_mul 2, hu, h]
  obtain ⟨k, hk, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) (hc.mono (subset_univ _))
    (show j ∈ Icc _ _ from ⟨h₀.trans_le hj, ht⟩)
  exact ⟨k, hk.1, he ▸ dslope_mul k, fun h ↦ he.symm.trans (h ▸ h₀)⟩

theorem model_cont (k : ℝ) : Continuous (model k) := by unfold model; fun_prop

theorem model_anti (hk : 0 ≤ k) : Antitone (model k) :=
  fun _ _ h ↦ Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hk)

theorem model_integral (he : k * j = Real.exp k - 1) (hz : k = 0 → j = 1) :
    mean (model k) = j := by
  rcases eq_or_ne k 0 with h | h
  · simp [mean, model, h, hz h]
  have hd (x : ℝ) : HasDerivAt (model k) (-k * model k x) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul k).exp using 1
    · rfl
    simp only [model, Pi.sub_apply]
    ring
  have hi := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ ↦ hd x)
    ((continuous_const.mul (model_cont k)).intervalIntegrable _ _)
  rw [integral_const_mul] at hi
  apply mul_left_cancel₀ h
  change -k * mean (model k) = _ at hi
  simp only [model, sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one] at hi
  linarith

theorem model_square (he : k * j = Real.exp k - 1) (hz : k = 0 → j = 1) :
    mean (fun x ↦ model k x ^ 2) = reference j k := by
  have ht : (fun x ↦ model k x ^ 2) = model (2 * k) := by
    ext x
    rw [model, model, mul_assoc, two_mul, Real.exp_add, sq]
  rw [ht]
  apply model_integral
  · rw [two_mul, Real.exp_add, show Real.exp k = k * j + 1 by linarith, reference]
    ring
  · intro h
    have hk : k = 0 := by linarith
    simp [reference, hk, hz hk]

end ProphetSeparation.Calibration.Moment
