module

public import ProphetSeparation.Calibration.Tangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The right derivative of the true speed

Each active probability contributes its survival-normalized load.
The residual supporting line bounds the logarithmic rate of decay,
including at a tie or an endpoint of an activation window.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Clock Finset

variable {n : ℕ} {I : Instance n} {v : Selector n} (s : Schedule I v (720 / 1000))

/-- Magnitude of the right logarithmic slope of clock speed. -/
def decay (z : ℝ) := z * (∑ i, loadAt s i z) * speed s z

theorem speed_pos (z : ℝ) : 0 < speed s z :=
  lt_of_lt_of_le (by norm_num) (speed_bounds s z).1

theorem live_load (z : ℝ) :
    (∑ i, others I s.x i (timeAt s z) * rate I s.x i (timeAt s z)) =
      s.live (timeAt s z) * ∑ i, loadAt s i z := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [s.live_eq i, loadAt, alive]
  have := s.survival_pos i (timeAt_nonneg s z)
  field_simp

variable {z : ℝ}

theorem decay_nonneg (hz : 0 ≤ z) : 0 ≤ decay s z :=
  mul_nonneg (mul_nonneg hz (sum_nonneg fun i _ ↦ loadAt_nonneg s i z)) (speed_pos s z).le

theorem decay_le (hz : 0 ≤ z) {p w : ℝ} (hp : p ≤ 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    decay s z ≤ 1 - p * speed s z * w / (261 / 100) := by
  have ht := mul_le_mul_of_nonneg_right (total_load s hz) (speed_pos s z).le
  have hs := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hw.1 hp).trans hw.2)
    (speed_pos s z).le
  unfold decay
  linarith only [ht, hs, speed_residual s z, speed_pos s z]

/-- The derivative is taken to the right, matching the active set of the clock. -/
theorem speed_right (hz : 0 < z) :
    HasDerivWithinAt (speed s) (-decay s z * speed s z / z) (Ici z) z := by
  have hm : MapsTo (timeAt s) (Ici z) (Ici (timeAt s z)) :=
    fun _ hy ↦ (timeAt_strict s).monotoneOn hz.le (hz.le.trans hy) hy
  have hd := (s.live_deriv (timeAt s z)).comp z (timeAt_deriv s hz).hasDerivWithinAt hm
  rw [live_load] at hd
  have h := s.live_pos (timeAt_nonneg s z)
  convert (hasDerivWithinAt_const z (Ici z) ((720 : ℝ) / 1000)).div hd h.ne' using 1
  · rfl
  · simp only [decay, speed, Function.comp_apply]
    field_simp
    ring

end ProphetSeparation.Calibration
