module

public import ProphetSeparation.Calibration.Recurrence
public import ProphetSeparation.Calibration.MassKnots
import ProphetSeparation.Calibration.Check1
import ProphetSeparation.Calibration.Check2
import ProphetSeparation.Calibration.Check3
import ProphetSeparation.Calibration.Check4
import ProphetSeparation.Calibration.Check5
import ProphetSeparation.Calibration.Check6
import ProphetSeparation.Calibration.Check7
import ProphetSeparation.Calibration.Check8
import ProphetSeparation.Calibration.Check9
import ProphetSeparation.Calibration.Check10
import ProphetSeparation.Calibration.Check11
import ProphetSeparation.Calibration.Check12
import ProphetSeparation.Calibration.Check13
import ProphetSeparation.Calibration.Check14
import ProphetSeparation.Calibration.Check15
import ProphetSeparation.Calibration.Check16
import ProphetSeparation.Calibration.Check17
import ProphetSeparation.Calibration.Check18
import ProphetSeparation.Calibration.Check19
import ProphetSeparation.Calibration.Check20
import ProphetSeparation.Calibration.Check21
import ProphetSeparation.Calibration.Check22
import ProphetSeparation.Calibration.Check23
import ProphetSeparation.Calibration.Check24
import ProphetSeparation.Calibration.Check25
import ProphetSeparation.Calibration.Check26
import ProphetSeparation.Calibration.Check27
import ProphetSeparation.Calibration.Check28
import ProphetSeparation.Calibration.Check29
import ProphetSeparation.Calibration.Check30
import ProphetSeparation.Calibration.Check31
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A polygonal upper bound on the actual speed

The mass-row certificates bound remaining scores at the 33 knots.
Convexity of the true speed then gives the bound everywhere, for
every selector, regardless of whether its windows fit.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration

open Set Clock Interpolation Mass

/-- Nominal speed at a grid knot. -/
def upperKnot (i : ℕ) : ℝ :=
  (720 / 1000) / (1 - (720 / 1000) * ordinate heights i)

/-- Left endpoint index on the nominal grid. -/
def slab (z : ℝ) : ℕ := min ⌊32 * z⌋₊ 31

/-- Linear interpolation of knot values on the nominal grid. -/
def polygon (f : ℕ → ℝ) (z : ℝ) : ℝ :=
  mix (32 * z - slab z) (f (slab z)) (f (slab z + 1))

/-- Piecewise linear upper speed supplied by the mass rows. -/
def upper : ℝ → ℝ := polygon upperKnot

private theorem all_knots {i : ℕ} (hi : 0 < i) (hu : i < 32) : AtKnot heights i := by
  interval_cases i
  · exact knot1
  · exact knot2
  · exact knot3
  · exact knot4
  · exact knot5
  · exact knot6
  · exact knot7
  · exact knot8
  · exact knot9
  · exact knot10
  · exact knot11
  · exact knot12
  · exact knot13
  · exact knot14
  · exact knot15
  · exact knot16
  · exact knot17
  · exact knot18
  · exact knot19
  · exact knot20
  · exact knot21
  · exact knot22
  · exact knot23
  · exact knot24
  · exact knot25
  · exact knot26
  · exact knot27
  · exact knot28
  · exact knot29
  · exact knot30
  · exact knot31

theorem ordinate_le {i : ℕ} (hi : i ≤ 32) : ordinate heights i ≤ 1 := by
  have h : heights i ≤ S := by interval_cases i <;> decide +kernel
  exact (div_le_one (by norm_num [S] : (0 : ℝ) < S)).mpr (Nat.cast_le.mpr h)

variable {n : ℕ} {I : Instance n} {w : Selector n} (s : Schedule I w (720 / 1000))

/-- The residual certificate holds at every knot, including both endpoints. -/
theorem residual_knot {i : ℕ} (hi : i ≤ 32) :
    residual s (i / 32) ≤ ordinate heights i := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have ht := (residual_bounds s zero_le_one le_rfl).2
    norm_num [ordinate, S] at ht ⊢
    exact ht.trans (by positivity)
  | of_succ i h ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · have he : heights 0 = S := by decide +kernel
      norm_num [ordinate, he, residual_zero, S]
    exact (all_knots hp h).step s ih

theorem speed_knot {i : ℕ} (hi : i ≤ 32) :
    speed s (i / 32) ≤ upperKnot i := by
  rw [speed, live_residual, upperKnot]
  apply div_le_div_of_nonneg_left (by norm_num)
  · linarith only [ordinate_le hi]
  · linarith only [residual_knot s hi]

theorem slab_le (z : ℝ) : slab z ≤ 31 := min_le_right _ _

theorem within_slab {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    32 * z - slab z ∈ Icc (0 : ℝ) 1 := by
  have h := Nat.floor_le (show 0 ≤ 32 * z by linarith [hz.1])
  unfold slab
  rw [Nat.cast_min, Nat.cast_ofNat]
  constructor
  · exact sub_nonneg.mpr ((min_le_left _ _).trans h)
  rw [sub_le_iff_le_add', ← min_add_add_right]
  exact le_min (Nat.lt_floor_add_one _).le (by linarith [hz.2])

/-- Every calibrated clock at 0.720 lies below the nominal polygon. -/
theorem speed_le_upper {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    speed s z ≤ upper z := by
  have hi := slab_le z
  have hp := within_slab hz
  have ha : 0 ≤ (slab z : ℝ) / 32 := by positivity
  have hb : (slab z : ℝ) / 32 ≤ ((slab z + 1 : ℕ) : ℝ) / 32 := by push_cast; linarith
  have he := speed_mix s ha hb hp
  have hz' : mix (32 * z - slab z) ((slab z : ℝ) / 32)
      (((slab z + 1 : ℕ) : ℝ) / 32) = z := by
    unfold mix
    push_cast
    ring
  rw [hz'] at he
  exact he.trans (mix_mono hp (speed_knot s (by omega)) (speed_knot s (by omega)))

end ProphetSeparation.Calibration
