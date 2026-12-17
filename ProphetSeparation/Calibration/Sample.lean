module

public import ProphetSeparation.Calibration.PrefixRatio
public import ProphetSeparation.Calibration.CurveCheck
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real values of the rational samples

The half-panels have width 1/256. All primary knots occur on this
grid. The interpolation and the exact trapezoid recurrence therefore
recover the function and its primitive at every sample.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Interpolation

/-- Half-panel coordinate. -/
def loc (i : ℕ) : ℝ := i / 256

/-- The spline through a rational array. -/
def curve (f : ℕ → ℚ) := spline (fun i ↦ (f i : ℝ))

variable {i k : ℕ}

theorem loc_mono : Monotone loc :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem loc_mark (i : ℕ) : loc (2*i) = mark i := by
  unfold loc mark
  push_cast
  ring

theorem loc_tick (i : ℕ) : loc (8*i) = tick i := by
  unfold loc tick
  push_cast
  ring

theorem loc_at (hi : i ≤ 256) :
    loc i ∈ Icc (tick (min (i/8) 31)) (tick (min (i/8) 31 + 1)) := by
  rw [← loc_tick, ← loc_tick]
  exact ⟨loc_mono (by omega), loc_mono (by omega)⟩

theorem curve_sample (f : ℕ → ℚ) (hi : i ≤ 256) :
    (qSample f i : ℝ) = curve f (loc i) := by
  rw [curve, spline_piece _ (show min (i/8) 31 < 32 by omega) (loc_at hi), mix_eq]
  unfold qSample loc
  push_cast
  ring

theorem curve_area (f : ℕ → ℚ) (hi : i ≤ 256) :
    (qArea f i : ℝ) = areaTo (curve f) (loc i) := by
  induction i with
  | zero => simp [loc, qArea, areaTo_zero]
  | succ i ih =>
    have hc : Continuous (curve f) := spline_cont _
    have ha : tick (i/8) ≤ loc i := by rw [← loc_tick]; exact loc_mono (by omega)
    have hb : loc (i+1) ≤ tick (i/8 + 1) := by rw [← loc_tick]; exact loc_mono (by omega)
    have hs : Straight (curve f) (loc i) (loc (i+1))
        (rise (fun j ↦ (f j : ℝ)) (i/8)) :=
      (spline_straight _ (show i/8 < 32 by omega)).mono ha hb
    have he := hs.area (loc_mono (Nat.le_succ i))
    rw [← areaTo_sub hc] at he
    rw [qArea, Rat.cast_add, ih (by omega), Rat.cast_div, Rat.cast_add,
      curve_sample _ (by omega), curve_sample _ hi]
    have hd : loc (i+1) - loc i = 1 / 256 := by unfold loc; push_cast; ring
    rw [hd] at he
    push_cast
    linarith only [he]

theorem mark_sub (i : ℕ) :
    Icc (mark i) (mark (i+1)) ⊆ Icc (tick (i/4)) (tick (i/4 + 1)) := by
  rw [← loc_tick, ← loc_tick, ← loc_mark, ← loc_mark]
  exact Icc_subset_Icc (loc_mono (by omega)) (loc_mono (by omega))

theorem speed_knot_cast (i : ℕ) : (qU i : ℝ) = upperKnot i := by
  unfold qU upperKnot Mass.ordinate
  push_cast
  rfl

theorem knot_bounds (hi : i ≤ 32) :
    720 / 1000 ≤ (qU i : ℝ) ∧ (qU i : ℝ) ≤ 261 / 100 ∧ 0 ≤ (qC i : ℝ) ∧
    tick i ^ 2 * ((qC i : ℝ) / qU i) ≤ (qPrefix qC i : ℝ) := by
  have h := Shape.every_spec knots_checked i (by omega)
  simp only [goodKnot, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold qTick at h
  rify at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem knot_falls (hi : i < 32) :
    (qU (i+1) : ℝ) ≤ (qU i : ℝ) ∧ (qC (i+1) : ℝ) ≤ (qC i : ℝ) := by
  have h := Shape.every_spec order_checked i hi
  simp only [fallingKnot, Bool.and_eq_true, decide_eq_true_eq] at h
  rify at h
  exact h

/-- Nominal speed data, including the time primitive on the positive half-line. -/
def nominal : Drift :=
  polygonDrift (fun i ↦ (qU i : ℝ)) (fun _ hi ↦ (knot_falls hi).1)
    (fun _ hi ↦ ⟨(by norm_num : (0 : ℝ) ≤ 720 / 1000).trans (knot_bounds hi).1,
      (knot_bounds hi).2.1⟩)

/-- Nominal tariff after the running minimum. -/
def costCurve := curve qC

/-- Ratio of the nominal tariff to the upper speed. -/
def ratio (x : ℝ) := costCurve x / nominal.G x

theorem nominal_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : nominal.G x = upper x := by
  change spline (fun i ↦ (qU i : ℝ)) x = polygon upperKnot x
  rw [spline_eq _ hx]
  exact congrArg (fun f ↦ polygon f x) (funext speed_knot_cast)

theorem nominal_pos (x : ℝ) : 0 < nominal.G x :=
  (by norm_num : (0 : ℝ) < 720 / 1000).trans_le
    (spline_bounds (f := fun i ↦ (qU i : ℝ)) (a := 720 / 1000) (b := 261 / 100)
      (fun _ hi ↦ ⟨(knot_bounds hi).1, (knot_bounds hi).2.1⟩) x).1

theorem cost_cont : Continuous costCurve := spline_cont (fun i ↦ (qC i : ℝ))

theorem cost_anti : Antitone costCurve := spline_anti (f := fun i ↦ (qC i : ℝ)) fun _ hi ↦ (knot_falls hi).2

theorem cost_nonneg (x : ℝ) : 0 ≤ costCurve x := by
  have he := cost_anti (min_le_right (max x 0) 1)
  have hh := (knot_bounds (i := 32) le_rfl).2.2.1
  have hk : costCurve 1 = (qC 32 : ℝ) := by
    rw [show (1 : ℝ) = tick 32 by norm_num [tick]]
    exact spline_knot (fun i ↦ (qC i : ℝ)) le_rfl
  rw [hk] at he
  have hx : min (max x 0) 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  unfold costCurve curve at he
  rw [spline_eq _ hx] at he
  exact hh.trans he

theorem ratio_cont : Continuous ratio :=
  cost_cont.div (show Continuous nominal.G from spline_cont (fun i ↦ (qU i : ℝ))) fun x ↦ (nominal_pos x).ne'

theorem ratio_factor (x : ℝ) : costCurve x = ratio x * nominal.G x :=
  (div_mul_cancel₀ _ (nominal_pos x).ne').symm

end ProphetSeparation.Calibration.Grid
