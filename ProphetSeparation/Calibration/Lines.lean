module

public import ProphetSeparation.Calibration.Nominal
public import ProphetSeparation.Calibration.HullCheck
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supporting lines of a checked polygon

Represent each price as the lower envelope of its segment lines.
The checked turns imply that a bracketed point has its minimum
at the indicated segment.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Finset

theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale]

theorem val_nonneg (n : ℕ) : 0 ≤ val n := div_nonneg (by positivity) scale_pos.le

theorem val_mono : Monotone val :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) scale_pos.le

theorem val_add (m n : ℕ) : val (m + n) = val m + val n := by simp [val, add_div]

theorem val_sub {m n : ℕ} (h : m ≤ n) : val (n - m) = val n - val m := by
  rw [val, Nat.cast_sub h, sub_div]
  rfl

theorem val_scale : val scale = 1 := div_self scale_pos.ne'

namespace Column

/-- Abscissa, in units of rank. -/
def x (b : Column) (i : ℕ) := val (b.X i)

/-- Ordinate, in units of price. -/
def y (b : Column) (i : ℕ) := val (b.Y i)

/-- Segment slope. -/
def slope (b : Column) (i : ℕ) : ℝ := b.dy i / (b.dx i : ℝ)

/-- Line extending one segment. -/
def line (b : Column) (i : ℕ) (r : ℝ) := b.y i + b.slope i * (r - b.x i)

/-- The lower envelope of the segment lines, extended to every real rank. -/
def price (b : Column) (r : ℝ) : ℝ :=
  if h : 0 < b.segments then
    (range b.segments).inf' (nonempty_range_iff.mpr h.ne') (fun i ↦ b.line i r)
  else 0

/-- The ordering and bill conditions checked in integer arithmetic. -/
structure Good (b : Column) : Prop where
  pos : 0 < b.segments
  first : b.X 0 = 0
  last : b.X b.segments = scale
  strict : ∀ i < b.segments, b.X i < b.X (i+1)
  rises : ∀ i < b.segments, b.Y i ≤ b.Y (i+1)
  lip : ∀ i < b.segments, b.dy i ≤ b.dx i
  turns : ∀ i, i+1 < b.segments → b.dy (i+1) * b.dx i ≤ b.dy i * b.dx (i+1)
  bill : total (fun i ↦ b.dx i * (b.Y i + b.Y (i+1))) b.segments ≤
    2 * scale * 532200408201

variable {b : Column} {i j : ℕ} {r : ℝ}

theorem good (h : b.hull = true) : b.Good := by
  simp only [hull, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, h0⟩, h1⟩, hs⟩, ht⟩, hb⟩ := h
  have he := Shape.every_spec hs
  simp only [segment, Bool.and_eq_true, decide_eq_true_eq] at he
  refine ⟨hp, h0, h1, fun i hi ↦ (he i hi).1.1, fun i hi ↦ (he i hi).1.2,
    fun i hi ↦ (he i hi).2, ?_, hb⟩
  intro i hi
  have hh := Shape.every_spec ht i (by omega)
  exact of_decide_eq_true hh

theorem line_left (b : Column) (i : ℕ) : b.line i (b.x i) = b.y i := by simp [line]

theorem line_straight (b : Column) (i : ℕ) (a c : ℝ) :
    Straight (b.line i) a c (b.slope i) := by
  intro x _ y _
  unfold line
  ring

namespace Good

variable (H : b.Good)
include H

theorem zero : b.x 0 = 0 := by simp [x, H.first, val]

theorem one : b.x b.segments = 1 := by rw [x, H.last, val_scale]

theorem step (hi : i < b.segments) : b.x i < b.x (i+1) :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr (H.strict i hi)) scale_pos

theorem order (h : i ≤ j) (hj : j ≤ b.segments) : b.x i ≤ b.x j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (H.step hj).le

theorem dx_pos (hi : i < b.segments) : (0 : ℝ) < b.dx i :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt (H.strict _ hi))

theorem unit (hi : i < b.segments) : b.slope i ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by positivity) (H.dx_pos hi).le,
    (div_le_one (H.dx_pos hi)).mpr (Nat.cast_le.mpr (H.lip _ hi))⟩

theorem slope_step (hi : i+1 < b.segments) : b.slope (i+1) ≤ b.slope i := by
  rw [slope, slope, div_le_div_iff₀ (H.dx_pos hi) (H.dx_pos (by omega))]
  exact_mod_cast H.turns _ hi

theorem right (hi : i < b.segments) : b.line i (b.x (i+1)) = b.y (i+1) := by
  rw [line, x, x, ← val_sub (H.strict _ hi).le]
  change b.y i + b.slope i * val (b.dx i) = b.y (i+1)
  have he : b.slope i * val (b.dx i) = val (b.dy i) := by
    have := H.dx_pos hi
    unfold slope val
    field_simp
  rw [he, dy, val_sub (H.rises i hi)]
  unfold y
  ring

theorem difference (hi : i+1 < b.segments) (r : ℝ) :
    b.line (i+1) r - b.line i r =
      (b.slope (i+1) - b.slope i) * (r - b.x (i+1)) := by
  have he := H.right (i := i) (by omega)
  unfold line at *
  linarith only [he]

theorem support (hi : i < b.segments) (hr : r ∈ Icc (b.x i) (b.x (i+1)))
    (hj : j < b.segments) : b.line i r ≤ b.line j r := by
  rcases le_total i j with h | h
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      refine (ih (by omega)).trans (sub_nonneg.mp ?_)
      rw [H.difference hj]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (H.slope_step hj))
        (sub_nonpos.mpr (hr.2.trans (H.order (by omega) hj.le)))
  induction h using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j h ih =>
    have hu : j + 1 < b.segments := by omega
    refine (ih hu).trans (sub_nonpos.mp ?_)
    rw [H.difference hu]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (H.slope_step hu))
      (sub_nonneg.mpr ((H.order h hi.le).trans hr.1))

theorem cont : Continuous b.price := by
  unfold price
  simp only [dite_eq_left H.pos]
  exact Continuous.finset_inf'_apply _ fun i _ ↦
    (show Continuous (b.line i) from
      continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))

theorem le_line (hi : i < b.segments) (r : ℝ) : b.price r ≤ b.line i r := by
  rw [price, dite_eq_left H.pos]
  exact Finset.inf'_le _ (mem_range.mpr hi)

theorem le_price {v : ℝ} (hv : ∀ i < b.segments, v ≤ b.line i r) : v ≤ b.price r := by
  rw [price, dite_eq_left H.pos]
  exact Finset.le_inf' _ _ fun i hi ↦ hv i (mem_range.mp hi)

theorem price_eq (hi : i < b.segments) (hr : r ∈ Icc (b.x i) (b.x (i+1))) :
    b.price r = b.line i r :=
  le_antisymm (H.le_line hi r) (H.le_price fun _ hj ↦ H.support hi hr hj)

theorem price_zero : b.price 0 = b.y 0 := by
  have ha := H.price_eq H.pos (left_mem_Icc.mpr (H.step H.pos).le)
  rwa [line_left, H.zero] at ha

theorem mono : Monotone b.price := by
  intro r z hr
  refine H.le_price fun i hi ↦ (H.le_line hi r).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hr _)
    (H.unit hi).1) _

theorem nonneg (hr : 0 ≤ r) : 0 ≤ b.price r :=
  (val_nonneg _).trans (H.price_zero.symm.trans_le (H.mono hr))

end Good

end Column

end ProphetSeparation.Calibration.Grid
