module

public import ProphetSeparation.Calibration.Fixed
public import ProphetSeparation.Calibration.Box
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding of signed scaled integers

The same division rule covers negative prices and positive moment
values. Negating a lower round gives the upper round.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

def value (i : ℤ) : ℝ := i / (scale : ℝ)

variable {a b : ℤ}

theorem value_mono : Monotone value :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (Int.cast_le.mpr h) scale_pos.le

@[simp] theorem value_nat (n : ℕ) : value n = val n := by simp [val, value]

theorem value_add (a b : ℤ) : value (a + b) = value a + value b := by
  simp [value, add_div]

theorem value_neg (a : ℤ) : value (-a) = -value a := by simp [value, neg_div]

theorem value_sub (a b : ℤ) : value (a - b) = value a - value b := by simp [value, sub_div]

theorem signed_down (a : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (Int.cast_pos.mpr hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem value_down (a : ℤ) (hb : 0 < b) : value (a / b) ≤ value a / (b : ℝ) := by
  unfold value
  rw [div_right_comm (a : ℝ)]
  exact div_le_div_of_nonneg_right (signed_down a hb) scale_pos.le

theorem value_up (a : ℤ) (hb : 0 < b) : value a / (b : ℝ) ≤ value (-(-a / b)) := by
  rw [value_neg, ← neg_le_neg_iff, neg_neg]
  simpa only [value_neg, neg_div] using value_down (-a) hb

theorem value_product (a b : ℤ) :
    value (a * b) / ((scale : ℤ) : ℝ) = value a * value b := by
  simp [value, div_mul_div_comm, div_div]

theorem value_recip (hb : 0 < b) :
    value ((scale : ℤ) * scale) / (b : ℝ) = (value b)⁻¹ := by
  have hs := scale_pos
  have ht : 0 < (b : ℝ) := by exact_mod_cast hb
  simp only [value, Int.cast_mul, Int.cast_natCast]
  field_simp

theorem value_pos (hb : 0 < b) : 0 < value b :=
  div_pos (Int.cast_pos.mpr hb) scale_pos

theorem value_scale : value scale = 1 := by
  simp [val, scale_pos.ne']
end ProphetSeparation.Calibration.Grid
