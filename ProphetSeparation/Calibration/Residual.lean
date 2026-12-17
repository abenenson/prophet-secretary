module

public import ProphetSeparation.Calibration.Path
public import ProphetSeparation.Crossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Label clocks and residual winning mass

At an actual knot, the residual splits into positive parts of conditional
scores minus normalized areas. Joint survival is an affine function of
the residual, giving the price identity. The actual speed is convex.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration

open Clock Interpolation Set Finset

variable {n : ℕ} {I : Instance n} {w : Selector n}
    (s : Schedule I w (720 / 1000))

/-- Normalized area for one label. -/
def own (i : Fin n) (z : ℝ) : ℝ := area I s.x i (timeAt s z) / (720 / 1000)

/-- Survival of a single label. -/
def alive (i : Fin n) (z : ℝ) : ℝ := survival I s.x i (timeAt s z)

/-- Contribution of one label to the remaining score. -/
def excess (i : Fin n) (z : ℝ) : ℝ :=
  (I i).mean fun v ↦ max (choiceProb I w i v - own s i z) 0

/-- Total remaining score in mass coordinates. -/
def residual (z : ℝ) : ℝ := ∑ i, excess s i z

theorem alive_pos (i : Fin n) (z : ℝ) : 0 < alive s i z :=
  s.survival_pos i (timeAt_nonneg s z)

theorem alive_le_one (i : Fin n) (z : ℝ) : alive s i z ≤ 1 :=
  survival_le_one I s.x i _

theorem own_zero (i : Fin n) : own s i 0 = 0 := by
  simp [own, timeAt_zero, area]

theorem own_cont (i : Fin n) : ContinuousOn (own s i) (Ici 0) :=
  ((continuous_iff_continuousAt.mpr fun x ↦ (s.area_deriv i x).continuousAt).comp_continuousOn
    (timeAt_cont s)).div_const _

theorem own_deriv (i : Fin n) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (own s i) (alive s i z)⁻¹ z := by
  have he := ((s.area_deriv i (timeAt s z)).comp z (timeAt_deriv s hz)).div_const (720 / 1000)
  have hu := s.others_pos i (timeAt_nonneg s z)
  have hv := s.survival_pos i (timeAt_nonneg s z)
  unfold speed at he
  rw [s.live_eq i] at he
  convert he using 1
  · rfl
  unfold alive
  field_simp

theorem coord_le_own (i : Fin n) {z : ℝ} (hz : 0 ≤ z) : z ≤ own s i z := by
  have h := s.clock_le_area i (timeAt_nonneg s z)
  rw [timeAt_clock s hz] at h
  rw [own, le_div_iff₀ (by norm_num : (0 : ℝ) < 720 / 1000), mul_comm]
  exact h

/-- The scores strictly above the own clock are precisely the active atoms. -/
theorem active_iff (i : Fin n) (v z : ℝ) :
    timeAt s z < s.x i v ↔ own s i z < choiceProb I w i v := by
  rw [← (s.area_strict i).lt_iff_lt (timeAt_nonneg s z) (s.duration i v).1, s.exactArea,
    own, div_lt_iff₀ (by norm_num : (0 : ℝ) < 720 / 1000), mul_comm (choiceProb I w i v)]

theorem excess_eq (i : Fin n) (z : ℝ) :
    excess s i z = s.bid (timeAt s z) i - s.part (timeAt s z) i := by
  unfold excess Schedule.bid Schedule.part rate Law.mean
  rw [sum_mul, Finset.sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  dsimp only
  by_cases h : timeAt s z < s.x i v
  · rw [max_eq_left (sub_nonneg.mpr ((active_iff s i v z).mp h).le)]
    simp only [own, ite_eq_left h]
    ring
  · have hu := le_of_not_gt (mt (active_iff s i v z).mpr h)
    simp [max_eq_right (sub_nonpos.mpr hu), h]

theorem residual_eq (z : ℝ) : residual s z = 1 - s.progress (timeAt s z) := by
  simp only [residual, excess_eq, sum_sub_distrib, s.progress_eq (by norm_num)]
  ring

theorem residual_zero : residual s 0 = 1 := by
  simp [residual_eq, timeAt_zero, Schedule.progress, s.paid_zero]

theorem residual_bounds {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    residual s z ∈ Icc 0 (1 - z) := by
  rw [residual_eq]
  refine ⟨sub_nonneg.mpr (s.progress_le_one (by norm_num) (timeAt_nonneg s z)), ?_⟩
  apply sub_le_sub_left
  have hc := coord_timeAt s hz
  exact hc.ge.trans (s.coord_le (by norm_num) (timeAt_nonneg s z) (hc.le.trans hz'))

/-- Conservation of selection mass in the normalized coordinate. -/
theorem live_residual (z : ℝ) :
    s.live (timeAt s z) = 1 - 720 / 1000 * residual s z := by
  rw [residual_eq, s.live_progress (by norm_num) (timeAt_nonneg s z)]
  ring

theorem speed_residual (z : ℝ) :
    speed s z * (1 / (720 / 1000) - residual s z) = 1 := by
  have hp := s.live_pos (timeAt_nonneg s z)
  rw [speed, show 1 / (720 / 1000) - residual s z =
    s.live (timeAt s z) / (720 / 1000) by rw [live_residual]; ring]
  field_simp

theorem timeAt_mix {a b p : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hp : p ∈ Icc (0 : ℝ) 1) :
    mix p (timeAt s a) (timeAt s b) ≤ timeAt s (mix p a b) := by
  have h := (timeAt_strict s).monotoneOn ha (ha.trans hb) hb
  have h0 := (timeAt_nonneg s a).trans (mix_mem hp h).1
  apply ((s.coord_strict (by norm_num)).le_iff_le h0 (timeAt_nonneg s _)).mp
  rw [coord_timeAt s (ha.trans (mix_mem hp hb).1)]
  have he := s.coord_mix (by norm_num) (timeAt_nonneg s a) h hp
  rwa [coord_timeAt s ha, coord_timeAt s (ha.trans hb)] at he

/-- The speed is convex in mass, so chords of upper estimates remain upper estimates. -/
theorem speed_mix {a b p : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hp : p ∈ Icc (0 : ℝ) 1) :
    speed s (mix p a b) ≤ mix p (speed s a) (speed s b) := by
  have h := (timeAt_strict s).monotoneOn ha (ha.trans hb) hb
  have h0 := (timeAt_nonneg s a).trans (mix_mem hp h).1
  have hl := s.live_mono h0 (timeAt_nonneg s _) (timeAt_mix s ha hb hp)
  have hu := (inv_anti₀ (s.live_pos h0) hl).trans
    (s.inv_live_mix (timeAt_nonneg s a) h hp)
  simp only [speed, div_eq_mul_inv, mix]
  unfold mix at hu
  linarith only [hu]

end ProphetSeparation.Calibration
