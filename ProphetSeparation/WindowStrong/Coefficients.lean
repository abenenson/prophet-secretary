module

public import ProphetSeparation.WindowStrong.Revenue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Time and prize coefficients for the reserved label

At rival mass `q`, reserve the last `0.728 - 0.26*q` for the named
label. Rival survival has the affine lower bound `1 - q*t`.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)


open Date

/-- Length of the final window offered to the named label. -/
def suffix (q : ℝ) := 0.728 - 0.26*q

/-- Survival lower bound accounting for both the named label and rivals. -/
def combined (q s t : ℝ) := (1-q*t)*(1-max (s-(1-t)) 0)

variable {q s : ℝ}

theorem suffix_mem (hq : q ∈ Icc (0:ℝ) 0.06) : suffix q ∈ Icc (0:ℝ) 1 := by
  unfold suffix
  constructor <;> linarith [hq.1, hq.2]

theorem named_coeff (hq : q ∈ Icc (0:ℝ) 0.06) :
    0.728*(1-q) ≤ ∫ t in (1-suffix q)..1, 1-q*t := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_id'.intervalIntegrable _ _).const_mul q),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  have hs : suffix q ≤ 0.728 := by unfold suffix; linarith [hq.1]
  have he : 0 ≤ 0.468 - suffix q + (suffix q)^2/2 := by
    linarith only [hs, sq_nonneg (suffix q - 0.728)]
  have hp := mul_nonneg hq.1 he
  unfold suffix at hp ⊢
  linarith only [hp]

theorem combined_cont (q s : ℝ) : Continuous (combined q s) := by unfold combined; fun_prop

private theorem suffix_integral (q : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t in (1-s)..1, combined q s t) =
      (2-s) - (1+q*(2-s))/2 + q/3 -
      ((2-s)*(1-s) - (1+q*(2-s))*(1-s)^2/2 + q*(1-s)^3/3) := by
  let F := fun t : ℝ ↦ (2-s)*t - (1+q*(2-s))*t^2/2 + q*t^3/3
  have he : (∫ t in (1-s)..1, combined q s t) = F 1 - F (1-s) := by
    refine integrate (sub_le_self _ hs.1) (by unfold F; fun_prop)
      (fun t ht ↦ ?_) (regular_of_continuous (combined_cont q s))
    have hd := hasDerivAt_id' t
    convert ((((hd.const_mul (2-s)).sub (((hd.pow 2).const_mul (1+q*(2-s))).div_const 2)).add
      (((hd.pow 3).const_mul q).div_const 3))).hasDerivWithinAt using 1
    rw [combined, max_eq_left (by linarith [ht.1])]
    norm_num
    ring
  rw [he]
  unfold F
  ring

theorem combined_integral (q : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, combined q s t) =
      1-s^2/2-q*((1-s^2)/2+s^3/6) := by
  have hc := combined_cont q s
  have he : (∫ t in (0:ℝ)..1-s, combined q s t) = ∫ t in (0:ℝ)..1-s, 1-q*t := by
    refine intervalIntegral.integral_congr_Ioo_of_le (sub_nonneg.mpr hs.2) fun t ht ↦ ?_
    rw [combined, max_eq_right (by linarith [ht.2]), sub_zero, mul_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1-s))
    (hc.intervalIntegrable _ 1), suffix_integral q hs, he,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_id'.intervalIntegrable _ _).const_mul q),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem rival_coeff (hq : q ∈ Icc (0:ℝ) 0.06) :
    0.72785 ≤ ∫ t in (0:ℝ)..1, combined q (suffix q) t := by
  rw [combined_integral q (suffix_mem hq)]
  have hs : 0.7124 ≤ suffix q := by unfold suffix; linarith [hq.2]
  have hu : suffix q ≤ 0.728 := by unfold suffix; linarith [hq.1]
  have hl : 0 ≤ suffix q := (suffix_mem hq).1
  have hm : suffix q = 0.728 - 0.26*q := rfl
  have hy := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
  have h2 : 0 ≤ 3*(suffix q+0.7124) - suffix q^2 - 0.7124*suffix q - 0.7124^2 := by
    linarith only [hs, hu, mul_le_mul_of_nonneg_right hu hl]
  have hx : (1-suffix q^2)/2+suffix q^3/6 ≤ (1-0.7124^2)/2+0.7124^3/6 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hs) h2]
  have hw := mul_le_mul_of_nonneg_left hx hq.1
  norm_num at hw
  linarith only [hm, hy, hw, hq.2, hs]

end ProphetSeparation.WindowStrong
