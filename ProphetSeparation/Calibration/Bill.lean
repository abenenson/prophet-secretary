module

public import ProphetSeparation.Calibration.Lines
public import ProphetSeparation.Calibration.Reduction
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The rank integral and the small-crossing bound

Each segment contributes its exact trapezoid. The checked bill
bounds their sum before any mixing. The zero-rank charge and
the endpoint bounds on the ratio cover the initial strip.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

/-- The family of all 128 prices. -/
def prices (i : ℕ) := (col i).price

/-- Certified common bill. -/
def ceiling : ℝ := 532200408201 / 10 ^ 12

variable {i j : ℕ} {b : Column}

theorem hull_good (hi : i < 128) : (col i).Good :=
  Column.good (Bool.and_eq_true _ _ |>.mp (Shape.every_spec hulls_checked i hi)).1

theorem Column.Good.area (H : b.Good) (hi : i ≤ b.segments) :
    areaTo b.price (b.x i) =
      (total (fun k ↦ b.dx k * (b.Y k + b.Y (k+1))) i : ℝ) / (2 * (scale : ℝ) ^ 2) := by
  induction i with
  | zero => simp [H.zero, areaTo_zero, total]
  | succ i ih =>
    have hs := (H.step hi).le
    have he : (∫ z in b.x i..b.x (i+1), b.price z) =
        ∫ z in b.x i..b.x (i+1), b.line i z := by
      apply integral_congr
      rw [uIcc_of_le hs]
      exact fun _ hz ↦ H.price_eq hi hz
    rw [← areaTo_sub H.cont, (b.line_straight i _ _).area hs, b.line_left, H.right hi,
      ih (by omega)] at he
    rw [sub_eq_iff_eq_add.mp he, total, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
      x, x, ← val_sub (H.strict i hi).le]
    unfold y val dx
    ring

theorem Column.Good.cost (H : b.Good) : areaTo b.price 1 ≤ ceiling := by
  have he := H.area (i := b.segments) le_rfl
  rw [H.one] at he
  refine he.trans_le ((div_le_div_of_nonneg_right (Nat.cast_le.mpr H.bill)
    (show 0 ≤ 2 * (scale : ℝ) ^ 2 by positivity)).trans_eq ?_)
  norm_num [ceiling, scale]

theorem prices_book : Book prices ceiling :=
  ⟨fun _ hi ↦ (hull_good hi).cont, fun _ hi _ hr ↦ (hull_good hi).nonneg hr.1,
    fun _ hi ↦ (hull_good hi).cost⟩

theorem endpoints (hi : i < 128) :
    ratio (mark i) ≤ val (col i).weight ∧ ratio (mark (i+1)) ≤ val (col i).weight ∧
    costCurve 0 * (1 / 32 / (1 - nominal.T (1 / 32))) +
      Slice.budget * (val (col i).weight * (1 / (720 / 1000))) ≤ (col i).y 0 := by
  have h := (Bool.and_eq_true _ _ |>.mp (Shape.every_spec hulls_checked i hi)).2
  simp only [Column.endpoints, Bool.and_eq_true, decide_eq_true_eq] at h
  rify at h
  have he : (qC 0 : ℝ) = costCurve 0 := by
    have hh := spline_knot (fun j ↦ (qC j : ℝ)) (i := 0) (by decide)
    rw [show tick 0 = 0 by norm_num [tick]] at hh
    exact hh.symm
  rw [ratio_mark hi.le, ratio_mark hi, time_node (i := 8) (by decide),
    show loc 8 = 1 / 32 by norm_num [loc], he] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem ratio_le_weight (hi : i < 128) {z : ℝ} (hz : z ∈ band i) :
    ratio z ≤ val (col i).weight :=
  ((ratio_panel hi).between ⟨hz.1.le, hz.2⟩).2.trans
    (max_le (endpoints hi).1 (endpoints hi).2.1)

theorem prices_short (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (i : ℕ) (hi : i < 128) :
    ∃ f : ℝ, 0 ≤ f ∧ costCurve 0 * (1 / 32 / (1 - nominal.T (1 / 32))) +
      Slice.budget * f ≤ prices i r ∧ ∀ z ∈ band i, Slice.base ratio z ≤ f := by
  have hu := hull_good hi
  refine ⟨val (col i).weight * (1 / (720 / 1000)),
    mul_nonneg (val_nonneg _) (by norm_num), ?_, ?_⟩
  · exact (endpoints hi).2.2.trans (hu.price_zero.symm.trans_le (hu.mono hr.1))
  exact fun _ hz ↦ mul_le_mul_of_nonneg_right (ratio_le_weight hi hz) (by norm_num)

theorem Column.Good.covered (H : b.Good) {q : Corner} {cost : ℕ}
    (h : b.covers j cost q = true) : val q.charge + val cost ≤ b.price (val q.rank) := by
  let i := digit 8 q.hints j
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
  change ((i < b.segments ∧ b.X i ≤ q.rank) ∧ q.rank ≤ b.X (i+1)) ∧
    (q.charge + cost) * b.dx i ≤
      b.Y i * (b.X (i+1) - q.rank) + b.Y (i+1) * (q.rank - b.X i) at h
  obtain ⟨⟨⟨hi, hx⟩, hu⟩, he⟩ := h
  rw [H.price_eq hi ⟨val_mono hx, val_mono hu⟩, ← val_add, line, x, y, slope]
  have hd := H.dx_pos hi
  have hs := scale_pos
  have ht := Nat.cast_le (α := ℝ) |>.mpr he
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hu, Nat.cast_sub hx] at ht
  unfold val
  field_simp
  rw [dy, Nat.cast_sub (H.rises i hi)]
  have hw : (b.dx i : ℝ) = (b.X (i+1) : ℝ) - b.X i :=
    Nat.cast_sub (H.strict i hi).le
  rw [hw] at ht ⊢
  linarith only [ht]

theorem Cell.all_check {a : Cell} {cs : List Column} (h : a.all j cs = true)
    (hi : i < cs.length) : a.check (j + i) (cs.getD i column0) = true := by
  induction cs generalizing i j with
  | nil => simp at hi
  | cons b bs ih =>
    rw [all, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [show j + (i+1) = j+1+i by omega]
      exact ih h.2 (Nat.lt_of_succ_lt_succ hi)

theorem Cell.check_col {a : Cell} (h : a.all 0 columns = true) (hi : i < 128) :
    a.check i (col i) = true := by
  have he := all_check (i := i) h (by rwa [columns_size])
  rwa [zero_add] at he

end ProphetSeparation.Calibration.Grid
