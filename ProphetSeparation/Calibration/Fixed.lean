module

public import ProphetSeparation.Calibration.Bill
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed integer division and reciprocal survival

Natural subtraction is truncated, so only use the lower difference
when the true quantity is nonnegative. The upper survival reciprocal
requires a separate positive-denominator test.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

variable {p t d i j : ℕ} {x y : ℝ}

theorem down_div (n : ℕ) (hd : 0 < d) : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
  exact_mod_cast Nat.div_mul_le_self n d

theorem up_div (n : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ up n d := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have h : n ≤ up n d * d := by
    unfold up
    have he := Nat.div_add_mod' (n + (d - 1)) d
    have hm := Nat.mod_lt (n + (d - 1)) hd
    omega
  exact_mod_cast h

theorem down_val (n : ℕ) (hd : 0 < d) : val (n / d) ≤ val n / d := by
  unfold val
  rw [div_right_comm (n : ℝ)]
  exact div_le_div_of_nonneg_right (down_div n hd) scale_pos.le

theorem up_val (n : ℕ) (hd : 0 < d) : val n / d ≤ val (up n d) := by
  unfold val
  rw [div_right_comm (n : ℝ)]
  exact div_le_div_of_nonneg_right (up_div n hd) scale_pos.le

theorem mul_down (i j : ℕ) : val (i * j / scale) ≤ val i * val j := by
  refine (down_val _ (show 0 < scale by decide)).trans_eq ?_
  simp only [val, Nat.cast_mul, div_mul_div_comm, div_div]

theorem mul_up (i j : ℕ) : val i * val j ≤ val (up (i * j) scale) := by
  refine le_trans (le_of_eq ?_) (up_val _ (show 0 < scale by decide))
  simp only [val, Nat.cast_mul, div_mul_div_comm, div_div]

theorem sub_lower (hi : val i ≤ x) (hj : y ≤ val j) (h : y ≤ x) :
    val (i - j) ≤ x - y := by
  rcases le_total j i with hji | hij
  · rw [val_sub hji]
    exact sub_le_sub hi hj
  rw [Nat.sub_eq_zero_of_le hij, show val 0 = 0 by simp [val]]
  exact sub_nonneg.mpr h

theorem sub_upper (hi : x ≤ val i) (hj : val j ≤ y) :
    x - y ≤ val (i - j) := by
  rcases le_total j i with hji | hij
  · rw [val_sub hji]
    exact sub_le_sub hi hj
  exact (sub_nonpos.mpr (hi.trans ((val_mono hij).trans hj))).trans (val_nonneg _)

theorem reciprocal_exact (ht : p * t < scale * scale) :
    val (scale * scale * scale) / (↑(scale * scale - p * t : ℕ) : ℝ) =
      (1 - val p * val t)⁻¹ := by
  have := scale_pos
  unfold val
  rw [Nat.cast_sub ht.le]
  push_cast
  field_simp

theorem reciprocal_down (ht : p * t < scale * scale) :
    val (scale * scale * scale / (scale * scale - p * t)) ≤ (1 - val p * val t)⁻¹ :=
  (down_val _ (Nat.sub_pos_of_lt ht)).trans_eq (reciprocal_exact ht)

theorem reciprocal_up (ht : p * t < scale * scale) :
    (1 - val p * val t)⁻¹ ≤ val (up (scale * scale * scale) (scale * scale - p * t)) :=
  (reciprocal_exact ht).symm.trans_le (up_val _ (Nat.sub_pos_of_lt ht))

theorem den_pos (ht : p * t < scale * scale) : 0 < 1 - val p * val t := by
  have hs := scale_pos
  apply sub_pos.mpr
  rw [val, val, div_mul_div_comm, div_lt_one (by positivity)]
  exact_mod_cast ht

end ProphetSeparation.Calibration.Grid
