module

public import ProphetSeparation.Date.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Interpolation in one opening time

Subtracting the upper bound 2 from the payment rate makes the weighted integral
convex in the opening time. The removed term has an explicit quadratic integral.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Sharp

open MeasureTheory Set

def weight (r t : ℝ) := min 1 (r + (1-t))

def score (L : ℝ → ℝ) (a e r : ℝ) :=
  a - a*r*e + ∫ t in (0:ℝ)..1, weight r t * L t

private theorem weight_regular (r : ℝ) : Date.Regular (weight r) :=
  Date.regular_of_continuous
    (continuous_const.min (continuous_const.add (continuous_const.sub continuous_id')))

private theorem weight_area {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, weight r t) = 1 - (1-r)^2/2 := by
  have h := (weight_regular r).int
  rw [← intervalIntegral.integral_add_adjacent_intervals (h 0 r) (h r 1)]
  rw [intervalIntegral.integral_congr_Ioo_of_le hr.1 (f := weight r) (g := fun _ ↦ 1)
    (fun t ht ↦ min_eq_left (by linarith only [ht.2]))]
  rw [intervalIntegral.integral_congr_Ioo_of_le hr.2 (f := weight r) (g := fun t ↦ (r+1)-t)
    (fun t ht ↦ by unfold weight; rw [min_eq_right (by linarith only [ht.1])]; ring)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _), integral_id,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem weight_chord {l u r : ℝ} (hr : r ∈ Icc l u) (t : ℝ) :
    (u-r)*weight l t + (r-l)*weight u t ≤ (u-l)*weight r t := by
  unfold weight
  rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr (hr.1.trans hr.2))] -- right-hand side
  apply le_min
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hr.2))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hr.1))).trans_eq (by ring)
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hr.2))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hr.1))).trans_eq (by ring)

theorem interpolate {L : ℝ → ℝ} (hL : Date.Regular L)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, L t ≤ 2)
    {a e l u r : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1) (hr : r ∈ Icc l u) :
    score L a e r ≤ max (score L a e l) (score L a e u) + (u-l)^2 / 4 := by
  have hlu := hr.1.trans hr.2
  rcases hlu.eq_or_lt with h | h
  · subst u
    have := le_antisymm hr.1 hr.2
    subst r
    simp
  let F (x t : ℝ) := weight x t * (L t - 2)
  have hi (x : ℝ) : IntervalIntegrable (F x) volume 0 1 :=
    ((weight_regular x).mul (hL.sub (Date.reg_const 2))).int 0 1
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      (∫ t in (0:ℝ)..1, F x t) = score L a e x - a + a*x*e - 2 + (1-x)^2 := by
    simp only [F, mul_sub, score]
    rw [intervalIntegral.integral_sub (((weight_regular x).mul hL).int 0 1)
      (((weight_regular x).int 0 1).mul_const 2), intervalIntegral.integral_mul_const,
      weight_area hx]
    ring
  have hc := intervalIntegral.integral_mono_on zero_le_one ((hi r).const_mul (u-l))
    (((hi l).const_mul (u-r)).add ((hi u).const_mul (r-l))) (fun t ht ↦ by
      simp only [F, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonpos_right (weight_chord hr t) (sub_nonpos.mpr (hb t ht)))
  rw [intervalIntegral.integral_add ((hi l).const_mul (u-r)) ((hi u).const_mul (r-l)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, he r ⟨hl.trans hr.1, hr.2.trans hu⟩,
    he l ⟨hl, hlu.trans hu⟩, he u ⟨hl.trans hlu, hu⟩] at hc
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (score L a e l) (score L a e u))
    (sub_nonneg.mpr hr.2)
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right (score L a e l) (score L a e u))
    (sub_nonneg.mpr hr.1)
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp
  linear_combination hc + h₁ + h₂ + mul_nonneg (sub_nonneg.mpr hlu) (sq_nonneg (2*r-l-u)) / 4

end ProphetSeparation.Sharp
