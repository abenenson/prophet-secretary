module

public import ProphetSeparation.Calibration.Rival
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Past area and the one-third correction

A cubic primitive implements the tangent inequality for the reciprocal
of the rival survival. Its derivative is compared on the interval before
a knot, so the active set is allowed to have arbitrary ties.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration

open Clock Interpolation Set Finset

variable {n : ℕ} {I : Instance n} {w : Selector n}
    (s : Schedule I w (720 / 1000))

/-- Corrected rival survival, evaluated one third of the own area back
from the knot. -/
def corrected (i : Fin n) (t : ℝ) : ℝ :=
  others I s.x i t - pressure s i t * area I s.x i t / 3

theorem corrected_pos (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : 0 < corrected s i t := by
  have h := rival_line s i le_rfl ht
  rw [show area I s.x i 0 = 0 by simp [area], sub_zero] at h
  unfold corrected
  linarith only [h, s.others_pos i le_rfl, s.others_pos i ht]

theorem corrected_le_one (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : corrected s i t ≤ 1 :=
  (sub_le_self _ (div_nonneg (mul_nonneg (pressure_nonneg s i ht)
    (s.area_nonneg i ht)) (by norm_num))).trans (s.others_le_one i ht)

/-- Accumulated difference between using the terminal own survival and
the actual own survival along the past interval. -/
def loss (i : Fin n) (u : ℝ) : ℝ :=
  survival I s.x i u * area I s.x i u - s.clock u

theorem loss_deriv (i : Fin n) (u : ℝ) :
    HasDerivWithinAt (loss s i) (rate I s.x i u * area I s.x i u) (Ici u) u := by
  have hd := ((survival_deriv I s.x i u).fun_mul
    (s.area_deriv i u).hasDerivWithinAt).fun_sub (s.clock_deriv u).hasDerivWithinAt
  rw [s.live_eq i, add_sub_cancel_right] at hd
  exact hd

/-- Cubic comparison primitive for the reciprocal tangent at `R`. -/
def cubic (i : Fin n) (b Y u : ℝ) : ℝ :=
  b * area I s.x i u ^ 2 - 2 / 3 * Y * area I s.x i u ^ 3

theorem cubic_deriv (i : Fin n) (b Y u : ℝ) :
    HasDerivAt (cubic s i b Y)
      (2 * area I s.x i u * (b - Y * area I s.x i u) * others I s.x i u) u := by
  have h := s.area_deriv i u
  convert ((h.pow 2).const_mul b).fun_sub ((h.pow 3).const_mul (2 / 3 * Y)) using 1
  · rfl
  · ring

/-- Integral bound from the past arc, including the rival pressure correction. -/
theorem past_loss (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    rate I s.x i t * area I s.x i t ^ 2 ≤ 2 * corrected s i t * loss s i t := by
  let Y := pressure s i t
  let R := corrected s i t
  let p := rate I s.x i t
  let b := 2 * R - others I s.x i t + Y * area I s.x i t
  let f := fun u ↦ p * cubic s i b Y u
  let g := fun u ↦ (2 * R ^ 2) * loss s i u
  have hc : Continuous (loss s i) :=
    ((survival_continuous I s.x i).mul
      (continuous_iff_continuousAt.mpr fun u ↦ (s.area_deriv i u).continuousAt)).sub
        (continuous_iff_continuousAt.mpr fun u ↦ (s.clock_deriv u).continuousAt)
  have he : f t ≤ g t := by
    refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (fun u _ ↦ ((cubic_deriv s i b Y u).const_mul p).continuousAt.continuousWithinAt)
      (fun u _ ↦ ((cubic_deriv s i b Y u).const_mul p).hasDerivWithinAt)
      (show f 0 ≤ g 0 by simp [f, g, cubic, loss, area, s.clock_zero])
      (continuous_const.mul hc).continuousOn
      (fun u _ ↦ (loss_deriv s i u).const_mul (2 * R ^ 2)) ?_ ⟨ht, le_rfl⟩
    intro u hu
    have hA := s.area_nonneg i hu.1
    have hB := s.others_pos i hu.1
    have htang : (b - Y * area I s.x i u) * others I s.x i u ≤ R ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (rival_line s i hu.1 hu.2.le) hB.le
      dsimp only [b, Y]
      linarith only [h, sq_nonneg (R - others I s.x i u)]
    have h1 := mul_le_mul_of_nonneg_left htang
      (mul_nonneg (rate_nonneg I s.x i t) hA)
    have h2 := mul_le_mul_of_nonneg_right (rate_anti s i hu.2.le)
      (mul_nonneg hA (sq_nonneg R))
    dsimp only [p]
    linarith only [h1, h2]
  have hf : cubic s i b Y t = R * area I s.x i t ^ 2 := by
    unfold cubic b R corrected Y
    ring
  dsimp only [f, g] at he
  rw [hf] at he
  apply le_of_mul_le_mul_left _ (corrected_pos s i ht)
  dsimp only [p, R] at he
  linarith only [he]

/-- At a knot, normalized area pays for the elapsed common clock and
a quadratic correction for the label's own hazard. -/
theorem past_knot (i : Fin n) {z : ℝ} (hz : 0 ≤ z) :
    720 / 1000 * (s.part (timeAt s z) i * own s i z) ≤
      2 * corrected s i (timeAt s z) * (alive s i z * own s i z - z) := by
  have h := past_loss s i (timeAt_nonneg s z)
  rw [loss, timeAt_clock s hz] at h
  unfold Schedule.part own alive
  linarith only [h]

/-- Crude bound on the own clock based on the active winning mass. -/
theorem past_length (i : Fin n) {z : ℝ} (hz : 0 ≤ z) :
    z ≤ own s i z * (1 - 720 / 1000 * (s.bid (timeAt s z) i + excess s i z) / 2) := by
  have ht := timeAt_nonneg s z
  have hl := (past_knot s i hz).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (corrected_le_one s i ht)
      (by norm_num : (0 : ℝ) ≤ 2)) (sub_nonneg.mpr (mass_le_alive_own s i hz)))
  have hu := mul_le_mul_of_nonneg_right (s.survival_bound (by norm_num) i ht)
    (hz.trans (coord_le_own s i hz))
  rw [excess_eq]
  unfold alive at hl
  linarith only [hl, hu]

/-- Upper bound for the denominator of the quadratic correction. -/
theorem corrected_bound (i : Fin n) {z : ℝ} (hz : 0 ≤ z) :
    alive s i z * corrected s i (timeAt s z) ≤
      1 - 720 / 1000 * residual s z - 720 / 1000 * z * pressure s i (timeAt s z) / 3 := by
  have h := mul_le_mul_of_nonneg_right (mass_le_alive_own s i hz)
    (pressure_nonneg s i (timeAt_nonneg s z))
  have he := live_residual s z
  rw [s.live_eq i] at he
  unfold alive own at h
  unfold corrected alive
  linarith only [he, h]

/-- The knot constraint with a tangent fixed for the whole winner-mass bin. -/
theorem past_tangent (i : Fin n) {z k R x : ℝ} (hz : 0 ≤ z)
    (hk : 0 ≤ k) (hk' : k ≤ 720 / 1000 * s.bid (timeAt s z) i)
    (hx : s.part (timeAt s z) i = s.bid (timeAt s z) i * x)
    (hv : 0 < s.bid (timeAt s z) i)
    (hR : alive s i z * corrected s i (timeAt s z) ≤ R) (t : ℝ) :
    z * rate I s.x i (timeAt s z) / s.bid (timeAt s z) i / alive s i z ≤
      (1 - k * t) * x + k * t ^ 2 * R / 2 := by
  let v := s.bid (timeAt s z) i
  let p := rate I s.x i (timeAt s z)
  let r := alive s i z * corrected s i (timeAt s z)
  have hr : 0 < r := mul_pos (alive_pos s i z) (corrected_pos s i (timeAt_nonneg s z))
  have hp : 0 ≤ p := rate_nonneg I s.x i _
  have he : p * own s i z = v * x := by
    rw [← show s.part (timeAt s z) i = v * x from hx]
    unfold Schedule.part own p
    ring
  have hq : k * x ^ 2 * v ≤ 2 * (r * (v * x) - corrected s i (timeAt s z) * (z * p)) := by
    have ha := mul_le_mul_of_nonneg_left (past_knot s i hz) hp
    rw [hx] at ha
    have hb := mul_le_mul_of_nonneg_right hk' (mul_nonneg (sq_nonneg x) hv.le)
    change k * x ^ 2 * v ≤ _
    dsimp only [r, v] at *
    linarith only [ha, hb, congrArg (fun y ↦ y * (s.bid (timeAt s z) i * x)) he,
      congrArg (fun y ↦ corrected s i (timeAt s z) * alive s i z * y) he]
  have hsq := mul_nonneg (mul_nonneg hk hv.le) (sq_nonneg (x - t * r))
  have hle := mul_le_mul_of_nonneg_right hR
    (mul_nonneg (mul_nonneg (mul_nonneg hk (sq_nonneg t)) hr.le) hv.le)
  rw [div_le_iff₀ (alive_pos s i z), div_le_iff₀ hv]
  apply le_of_mul_le_mul_left _ (corrected_pos s i (timeAt_nonneg s z))
  dsimp only [r, v, p] at *
  linarith only [hq, hsq, hle]

end ProphetSeparation.Calibration
