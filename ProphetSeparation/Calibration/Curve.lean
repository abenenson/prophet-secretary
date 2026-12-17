module

public import ProphetSeparation.Calibration.Bin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supporting lines of the comparison curve

The inverse is only used through a lower witness. Extend the curve
linearly at the right endpoint. The supporting inequality then works
for all lower witnesses, including arguments larger than one.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Bin

open Set

variable (B : Bin)

/-- Denominator in the survival estimate. -/
def den (x : ℝ) : ℝ := B.r + B.d * (1 - x)

/-- Slope of the survival estimate. -/
def gradient (x : ℝ) : ℝ := B.k * B.r / B.den x ^ 2

/-- Slope of the comparison curve. -/
def slopeAt (x : ℝ) : ℝ := B.cap x * B.b + B.gradient x * (B.b * x + B.c)

/-- The comparison curve with its affine continuation at one. -/
def extended (x : ℝ) : ℝ :=
  if x ≤ 1 then B.curve x else B.curve 1 + B.slopeAt 1 * (x - 1)

variable {B} {x y : ℝ} (h : B.Valid)

include h

theorem Valid.den_pos (hx : x ≤ 1) : 0 < B.den x :=
  add_pos_of_pos_of_nonneg h.pos (mul_nonneg h.d_nonneg (sub_nonneg.mpr hx))

theorem Valid.cap_pos (hx : x ∈ Icc (0 : ℝ) 1) : 0 < B.cap x := by
  apply sub_pos.mpr
  apply (div_lt_one (h.den_pos hx.2)).mpr
  rcases hx.2.eq_or_lt with rfl | hl
  · simpa [den] using h.pos
  have hm := mul_lt_mul_of_pos_right h.margin (sub_pos.mpr hl)
  unfold den
  linarith only [hm, mul_nonneg h.pos.le hx.1]

theorem Valid.gradient_nonneg (x : ℝ) : 0 ≤ B.gradient x :=
  div_nonneg (mul_nonneg h.k_nonneg h.pos.le) (sq_nonneg _)

theorem Valid.slope_pos (hx : x ∈ Icc (0 : ℝ) 1) : 0 < B.slopeAt x :=
  add_pos_of_pos_of_nonneg (mul_pos (h.cap_pos hx) h.slope.1)
    (mul_nonneg (h.gradient_nonneg x) (add_nonneg (mul_nonneg h.slope.1.le hx.1) h.offset))

theorem Valid.cap_support (hx : x ≤ 1) (hy : y ≤ 1) :
    B.gradient x * (y - x) ≤ B.cap y - B.cap x := by
  have dx := h.den_pos hx
  have dy := h.den_pos hy
  have he : B.cap y - B.cap x - B.gradient x * (y - x) =
      B.k * B.r * B.d * (y - x) ^ 2 / (B.den x ^ 2 * B.den y) := by
    change 1 - B.k * (1 - y) / B.den y - (1 - B.k * (1 - x) / B.den x) -
      B.k * B.r / B.den x ^ 2 * (y - x) = _
    field_simp
    unfold den
    ring
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h.k_nonneg h.pos.le)
    h.d_nonneg) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) dy.le)

theorem Valid.curve_support (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    B.slopeAt x * (y - x) ≤ B.curve y - B.curve x := by
  have ht := mul_le_mul_of_nonneg_right (h.cap_support hx.2 hy.2)
    (add_nonneg (mul_nonneg h.slope.1.le hy.1) h.offset)
  have hq := mul_nonneg (mul_nonneg (h.gradient_nonneg x) h.slope.1.le) (sq_nonneg (y - x))
  unfold slopeAt curve
  linarith only [ht, hq]

theorem Valid.slope_mono : MonotoneOn B.slopeAt (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
  linarith only [h.curve_support ha hb, h.curve_support hb ha]

/-- The only inverse comparison needed by the discrete partition. -/
theorem Valid.support (hx : x ∈ Icc (0 : ℝ) 1) (hy : 0 ≤ y) :
    B.slopeAt x * (y - x) ≤ B.extended y - B.curve x := by
  unfold extended
  split
  · next hy' => exact h.curve_support hx ⟨hy, hy'⟩
  · next hy' =>
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hs := mul_le_mul_of_nonneg_right (h.slope_mono hx h1 hx.2)
      (sub_nonneg.mpr (le_of_not_ge hy'))
    linarith only [hs, h.curve_support hx h1]

omit h in
theorem extended_one (x : ℝ) (hx : 1 < x) :
    B.extended x = B.b + B.c + (B.b + B.k * (B.b + B.c) / B.r) * (x - 1) := by
  rw [extended, ite_eq_right hx.not_ge]
  simp only [curve, cap, slopeAt, gradient, den, sub_self, mul_zero, add_zero, zero_div,
    sub_zero, mul_one, one_mul]
  by_cases h0 : B.r = 0
  · simp [h0]
  field_simp

end ProphetSeparation.Calibration.Bin
