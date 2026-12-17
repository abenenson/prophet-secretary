module

public import ProphetSeparation.Calibration.Sample
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The certified nominal data

The true ratio integral is bounded by the rational quadrature.
The nominal polygon, its tariff and their ratio consequently meet
all the hypotheses on the clock side of the reduction.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

variable {i : ℕ}

theorem ratio_fractional (hi : i < 32) : Fractional ratio (tick i) (tick (i+1)) := by
  exact ⟨nominal.G, costCurve, _, _,
    spline_straight (fun j ↦ (qU j : ℝ)) hi, spline_straight (fun j ↦ (qC j : ℝ)) hi,
    (spline_anti (f := fun j ↦ (qU j : ℝ)) fun _ hj ↦ (knot_falls hj).1).antitoneOn _,
    fun x _ ↦ nominal_pos x, fun x _ ↦ ratio_factor x⟩

theorem ratio_panel (hi : i < 128) : Fractional ratio (mark i) (mark (i+1)) := by
  have ha := (mark_sub i) (left_mem_Icc.mpr (mark_mono (Nat.le_succ i)))
  have hb := (mark_sub i) (right_mem_Icc.mpr (mark_mono (Nat.le_succ i)))
  exact (ratio_fractional (show i/4 < 32 by omega)).restrict ha.1 hb.2

theorem ratio_knot (hi : i ≤ 32) : ratio (tick i) = (qC i : ℝ) / (qU i : ℝ) := by
  change spline (fun j ↦ (qC j : ℝ)) (tick i) /
    spline (fun j ↦ (qU j : ℝ)) (tick i) = _
  rw [spline_knot _ hi, spline_knot _ hi]

theorem ratio_tariff : Tariff ratio := by
  apply tariff_of_prefix (p := fun i ↦ (qPrefix qC i : ℝ)) ratio_cont
    (fun z _ ↦ div_nonneg (cost_nonneg z) (nominal_pos z).le) (fun _ ↦ ratio_fractional)
  · simp [qPrefix]
  · intro i hi
    rw [ratio_knot hi.le, ratio_knot hi, qPrefix]
    unfold qTick tick
    push_cast
    rfl
  intro i hi
  rw [ratio_knot hi]
  exact (knot_bounds hi).2.2.2

theorem ratio_sample (hi : i ≤ 256) : (qW qC i : ℝ) = ratio (loc i) := by
  rw [qW, Rat.cast_div, curve_sample _ hi, curve_sample _ hi]
  rfl

theorem ratio_mark (hi : i ≤ 128) : (qW qC (2*i) : ℝ) = ratio (mark i) := by
  rw [ratio_sample (by omega), loc_mark]

theorem ratio_primitive (hi : i ≤ 128) : areaTo ratio (mark i) ≤ (qFee qC i : ℝ) := by
  induction i with
  | zero => simp [qFee, mark, areaTo_zero]
  | succ i ih =>
    have h := ih (by omega)
    have hf := ratio_panel hi
    have hd : mark (i+1) - mark i = 1 / 128 := by unfold mark; push_cast; ring
    have hm : mark i < mark (i+1) := by linarith only [hd]
    have ht : loc (2*i+1) = (mark i + mark (i+1)) / 2 := by
      unfold loc mark
      push_cast
      ring
    rw [qFee]
    split
    · next hw =>
        have hw' := Rat.cast_le (K := ℝ) |>.mpr hw
        rw [ratio_mark hi, ratio_mark (by omega)] at hw'
        have he := hf.integral_mid ratio_cont hm hw'
        rw [← areaTo_sub ratio_cont, hd] at he
        rw [Rat.cast_add, Rat.cast_div, ratio_sample (by omega), ht]
        push_cast
        linarith only [he, h]
    · next hw =>
        have hw' := Rat.cast_lt (K := ℝ) |>.mpr (lt_of_not_ge hw)
        rw [ratio_mark (by omega), ratio_mark hi] at hw'
        have he := (hf.rising hm hw').trapezoid ratio_cont hm.le
        rw [← areaTo_sub ratio_cont, hd] at he
        rw [Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_add,
          ratio_mark (by omega), ratio_mark hi]
        push_cast
        linarith only [he, h]

theorem time_node (hi : i ≤ 256) : (qArea qU i : ℝ) = nominal.T (loc i) := by
  rw [curve_area _ hi, nominal.integral _ (by unfold loc; positivity)]
  rfl

theorem cost_node (hi : i ≤ 256) : (qArea qC i : ℝ) = areaTo costCurve (loc i) :=
  curve_area qC hi

theorem balance_real :
    nominal.T (1 / 32) < 1 ∧ nominal.T 1 - 1 ≤ Slice.budget ∧
    532225503081 / 10 ^ 12 ≤ areaTo costCurve 1 * (1 / (720 / 1000)) - (qFee qC 128 : ℝ) := by
  have h := balance_checked
  simp only [balance, Bool.and_eq_true, decide_eq_true_eq] at h
  rify at h
  rw [time_node (i := 8) (by decide), time_node (i := 256) le_rfl, cost_node le_rfl,
    show loc 8 = 1 / 32 by norm_num [loc], show loc 256 = 1 by norm_num [loc]] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The nominal clock and tariff meet the analytic requirements of the one-stage method. -/
theorem nominal_plan : Plan nominal costCurve ratio := by
  refine ⟨fun _ ↦ nominal_eq, balance_real.2.1, balance_real.1, cost_cont,
    cost_anti.antitoneOn _, ratio_tariff, ?_⟩
  intro z hz
  rw [Drift.flow, max_eq_left hz.1]
  exact ratio_factor z

/-- Certified lower bound on nominal availability. -/
theorem availability_lower : 532225503081 / 10 ^ 12 ≤ availability costCurve ratio := by
  have h := ratio_primitive (i := 128) le_rfl
  rw [show mark 128 = 1 by norm_num [mark]] at h
  exact balance_real.2.2.trans (sub_le_sub_left h _)

/-- Interpretation of one unsigned fixed-point coefficient. -/
def val (x : ℕ) : ℝ := x / scale

/-- Membership in one column of a packed array of enclosures. -/
def enclosed (l u i : ℕ) := Icc (val (digit 48 l i)) (val (digit 48 u i))

theorem enclosed_of_test {l u : ℕ} {x : ℚ} (h : enclosesQ l u i x = true) :
    (x : ℝ) ∈ enclosed l u i := by
  simp only [enclosesQ, Bool.and_eq_true, decide_eq_true_eq] at h
  rify at h
  exact h

theorem node_values (hi : i ≤ 256) :
    nominal.G (loc i) ∈ enclosed signals.uLo signals.uHi i ∧
    costCurve (loc i) ∈ enclosed signals.cLo signals.cHi i ∧
    nominal.T (loc i) ∈ enclosed primitives.tLo primitives.tHi i ∧
    areaTo costCurve (loc i) ∈ enclosed primitives.fLo primitives.fHi i := by
  have h := Shape.every_spec nodes_checked i (by omega)
  simp only [node, Bool.and_eq_true] at h
  have ha := enclosed_of_test h.1.1.1
  have hb := enclosed_of_test h.1.1.2
  have hc := enclosed_of_test h.1.2
  have hd := enclosed_of_test h.2
  rw [curve_sample _ hi] at ha hb
  rw [time_node hi] at hc
  rw [cost_node hi] at hd
  exact ⟨ha, hb, hc, hd⟩

end ProphetSeparation.Calibration.Grid
