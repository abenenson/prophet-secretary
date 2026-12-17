module

public import ProphetSeparation.Calibration.RateBounds
public import ProphetSeparation.Calibration.TileTest
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic of a signed prefix fee

Keep products at double precision until the signed subtraction.
Truncation can only increase this upper bound. The sign of the
coefficient determines which endpoint of the prefix to use.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Slice

variable {a : Calc} {v : Rates} {s t : Slice} {b : Cell} {i W : ℕ} {z : ℝ}

/-- Products of two fixed-point entries are kept at double precision. -/
def twiceScaled (n : ℕ) : ℝ := val n / scale

def Rates.raw (v : Rates) (W hi lo m k : ℕ) : ℕ :=
  let j := if v.plus ≤ W + v.minus then hi else lo
  (W + v.minus) * j + v.twice * m - (v.plus * j + v.deduction * k)

def Cell.hi (b : Cell) (i : ℕ) := up (digit 64 b.sums.jHigh (min (i+1) b.finish)) 256
def Cell.lo (b : Cell) (i : ℕ) := digit 64 b.sums.jLow (min i b.start) / 128
def Cell.m (b : Cell) (i : ℕ) := up (digit 64 b.sums.nHigh (min (i+1) b.finish)) 256
def Cell.k (b : Cell) (i : ℕ) := digit 64 b.sums.kLow (min i b.start) / 128

def Cell.inner (b : Cell) (i W : ℕ) :=
  let v := b.rates
  up (W * (v.inv - scale)) scale +
    up (v.bound * v.raw W (b.hi i) (b.lo i) (b.m i) (b.k i)) (scale * scale)

def Rates.outer (v : Rates) (i W : ℕ) :=
  up (W * (if i * scale ≤ v.stop * 128 then max v.inv v.tail else v.inv)) scale

theorem twice_add (x y : ℕ) : twiceScaled (x + y) = twiceScaled x + twiceScaled y := by
  rw [twiceScaled, val_add, add_div]
  rfl

theorem twice_mul (x y : ℕ) : twiceScaled (x * y) = val x * val y := by
  simp only [twiceScaled, val, Nat.cast_mul, div_mul_div_comm, div_div]

theorem twice_sub (x y : ℕ) : twiceScaled x - twiceScaled y ≤ twiceScaled (x - y) := by
  unfold twiceScaled
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (sub_upper le_rfl le_rfl) scale_pos.le

theorem twice_up (x y : ℕ) : val x * twiceScaled y ≤ val (up (x * y) (scale * scale)) := by
  have hs := scale_pos
  refine le_trans (le_of_eq ?_) (up_val _ (show 0 < scale * scale by decide))
  simp only [twiceScaled, val, Nat.cast_mul]
  field_simp

theorem Rates.select (v : Rates) (W : ℕ) {hi lo : ℕ} {j : ℝ}
    (hu : j ≤ val hi) (hl : val lo ≤ j) :
    (val W + val v.minus - val v.plus) * j ≤
      (val W + val v.minus - val v.plus) *
        val (if v.plus ≤ W + v.minus then hi else lo) := by
  split
  next h =>
    have hh := val_mono h
    rw [val_add] at hh
    exact mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hh)
  next h =>
    have hh := val_mono (le_of_not_ge h)
    rw [val_add] at hh
    exact mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr hh)

theorem Rates.raw_le (v : Rates) (W m k : ℕ) {hi lo : ℕ} {j : ℝ}
    (hu : j ≤ val hi) (hl : val lo ≤ j) :
    (val W + val v.minus - val v.plus) * j + val v.twice * val m - val v.deduction * val k ≤
      twiceScaled (v.raw W hi lo m k) := by
  unfold raw
  dsimp only
  refine le_trans ?_ (twice_sub _ _)
  rw [twice_add, twice_add, twice_mul, twice_mul, twice_mul, twice_mul, val_add]
  linarith only [v.select W hu hl]

theorem Cell.fee_eq (b : Cell) (i W : ℕ) :
    b.fee i W =
      if i < b.finish then
        if i + 1 ≤ b.start then b.inner i W else max (b.rates.outer i W) (b.inner i W)
      else b.rates.outer i W := rfl

theorem Cell.inner_le (h : i < b.finish) : b.inner i W ≤ b.fee i W := by
  rw [fee_eq, ite_eq_left h]
  split
  · exact le_rfl
  exact le_max_right _ _

theorem Cell.outer_le (h : b.start < i + 1) : b.rates.outer i W ≤ b.fee i W := by
  rw [fee_eq, ite_eq_right (not_le.mpr h)]
  split
  · exact le_max_left _ _
  exact le_rfl

end ProphetSeparation.Calibration.Grid
