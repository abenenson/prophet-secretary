module

public import ProphetSeparation.Elapsed
public import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The actual clock in mass coordinates

The change of variable is made on the entire nonnegative ray, before
imposing any bound on the lengths of the activation windows.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration

open Set Clock Filter
open scoped Topology

variable {n : ℕ} {I : Instance n} {w : Selector n}
    (s : Schedule I w (720 / 1000))

/-- Remaining time at normalized mass coordinate `z`. -/
def timeAt (z : ℝ) : ℝ := (s.reaches (max z 0) (le_max_right _ _)).choose

/-- Speed of elapsed time with respect to normalized mass. -/
def speed (z : ℝ) : ℝ := (720 / 1000) / s.live (timeAt s z)

theorem timeAt_nonneg (z : ℝ) : 0 ≤ timeAt s z :=
  (s.reaches (max z 0) (le_max_right _ _)).choose_spec.1

theorem timeAt_clock {z : ℝ} (hz : 0 ≤ z) :
    s.clock (timeAt s z) = 720 / 1000 * z := by
  exact (s.reaches (max z 0) (le_max_right _ _)).choose_spec.2.trans
    (congrArg ((720 / 1000 : ℝ) * ·) (max_eq_left hz))

theorem timeAt_zero : timeAt s 0 = 0 := by
  apply s.clock_strict.injOn (timeAt_nonneg s 0) (le_refl 0)
  rw [timeAt_clock s le_rfl, mul_zero, s.clock_zero]

theorem coord_timeAt {z : ℝ} (hz : 0 ≤ z) : s.coord (timeAt s z) = z := by
  rw [Schedule.coord, timeAt_clock s hz, mul_div_cancel_left₀ _ (by norm_num)]

theorem timeAt_coord {t : ℝ} (ht : 0 ≤ t) : timeAt s (s.coord t) = t := by
  have hc := s.coord_strict (by norm_num)
  apply hc.injOn (timeAt_nonneg s _) ht
  exact coord_timeAt s (div_nonneg (s.clock_nonneg ht) (by norm_num))

theorem timeAt_strict : StrictMonoOn (timeAt s) (Ici 0) := by
  intro a ha b hb hab
  apply (s.clock_strict.lt_iff_lt (timeAt_nonneg s a) (timeAt_nonneg s b)).mp
  rw [timeAt_clock s ha, timeAt_clock s hb]
  exact mul_lt_mul_of_pos_left hab (by norm_num)

/-- The normalized clock is an order isomorphism on the nonnegative ray. -/
def timeIso : Ici (0 : ℝ) ≃o Ici (0 : ℝ) where
  toFun z := ⟨timeAt s z, timeAt_nonneg s z⟩
  invFun t := ⟨s.coord t, div_nonneg (s.clock_nonneg t.2) (by norm_num)⟩
  left_inv z := Subtype.ext (coord_timeAt s z.2)
  right_inv t := Subtype.ext (timeAt_coord s t.2)
  map_rel_iff' := fun {x y} ↦ (timeAt_strict s).le_iff_le x.2 y.2

theorem timeAt_cont : ContinuousOn (timeAt s) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (timeIso s).continuous

theorem speed_cont : ContinuousOn (speed s) (Ici 0) :=
  continuousOn_const.div (s.live_continuous.comp_continuousOn (timeAt_cont s))
    fun z _ ↦ (s.live_pos (timeAt_nonneg s z)).ne'

theorem speed_bounds (z : ℝ) : speed s z ∈ Icc (720 / 1000) (18 / 7) := by
  have ht := timeAt_nonneg s z
  have hl := s.live_lower ht
  have hu := s.live_le_one ht
  unfold speed
  rw [mem_Icc, le_div_iff₀ (s.live_pos ht), div_le_iff₀ (s.live_pos ht)]
  constructor <;> linarith

theorem speed_anti : AntitoneOn (speed s) (Ici 0) := by
  intro a ha b hb hab
  exact div_le_div_of_nonneg_left (by norm_num) (s.live_pos (timeAt_nonneg s a))
    (s.live_mono (timeAt_nonneg s a) (timeAt_nonneg s b)
      ((timeAt_strict s).monotoneOn ha hb hab))

/-- Inverting the clock differentiates time on the open ray. -/
theorem timeAt_deriv {z : ℝ} (hz : 0 < z) : HasDerivAt (timeAt s) (speed s z) z := by
  have hg := (timeAt_cont s).continuousAt (Ici_mem_nhds hz)
  have hf := s.coord_deriv (timeAt s z)
  have hd := div_pos (s.live_pos (timeAt_nonneg s z)) (by norm_num : (0 : ℝ) < 720 / 1000)
  rw [speed, ← inv_div]
  apply HasDerivAt.of_local_left_inverse hg hf hd.ne'
  filter_upwards [Ici_mem_nhds hz] with y hy using coord_timeAt s hy

/-- The consumption of time is the integral of reciprocal joint survival. -/
theorem time_eq_integral_to {b : ℝ} (hb : 0 ≤ b) :
    timeAt s b = ∫ z in (0 : ℝ)..b, speed s z := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
    ((timeAt_cont s).mono Icc_subset_Ici_self)
    (fun z hz ↦ timeAt_deriv s hz.1)
    (((speed_cont s).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb)
  rw [h, timeAt_zero, sub_zero]

/-- Time needed to reach unit mass. -/
theorem time_eq_integral : timeAt s 1 = ∫ z in (0 : ℝ)..1, speed s z :=
  time_eq_integral_to s zero_le_one

/-- An integral bound ensures that every activation fits. -/
theorem fits_of_integral (h : (∫ z in (0 : ℝ)..1, speed s z) ≤ 1) :
    (720 : ℝ) / 1000 ≤ s.clock 1 := by
  rw [← time_eq_integral s] at h
  have hc := s.clock_strict.monotoneOn (timeAt_nonneg s 1) zero_le_one h
  rwa [timeAt_clock s zero_le_one, mul_one] at hc

end ProphetSeparation.Calibration
