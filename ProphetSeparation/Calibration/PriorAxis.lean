module

public import ProphetSeparation.Calibration.Lags
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiation along the probability axis

At fixed crossing time each additional derivative raises the
reciprocal power and introduces a factor of time lag. At probability
zero continuity suffices for interpolation.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

open Grid Filter
open scoped Topology

variable {D : Drift} {p L : ℝ} {s : Slice}

theorem moment_power (s : Slice) (b : Bool) (m q : ℕ) :
    s.moment b m q = s.D.power s.p s.a (s.kernel b q) m s.L := rfl

theorem Valid.lag_power (H : s.Valid) (b : Bool) (m q : ℕ) :
    s.moment b m (q+1) = s.D.T s.L * s.moment b m q -
      s.D.power s.p s.a (fun z ↦ s.kernel b q z * s.D.T z) m s.L := by
  have hc : Continuous (fun z ↦ s.kernel b q z * s.D.T z * s.h z ^ m) :=
    ((s.kernel_cont b q).mul s.D.T_cont).mul (H.h_cont.pow m)
  change s.moment b m (q+1) = s.D.T s.L * s.moment b m q -
    ∫ z in (0 : ℝ)..s.L, s.kernel b q z * s.D.T z * s.h z ^ m
  unfold moment areaTo
  rw [← integral_const_mul, ← integral_sub
    (((H.moment_cont b m q).intervalIntegrable _ _).const_mul _)
    (hc.intervalIntegrable _ _)]
  apply integral_congr
  intro z _
  simp only [kernel, lag, pow_succ]
  ring

theorem prior_cont (H : (mk D p L).Valid) (b : Bool) (m q : ℕ) :
    ContinuousWithinAt (fun y ↦ (mk D y L).moment b m q) (Ici 0) p := by
  have ha : Continuous (fun y ↦ 1 - y * D.T L) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  exact D.tendsto_power (P := fun y ↦ y) (A := fun y ↦ 1 - y * D.T L)
    (W := fun _ ↦ L) H.prob.1 H.pos continuousWithinAt_id
    ha.continuousWithinAt tendsto_const_nhds self_mem_nhdsWithin
    ((mk D p L).kernel_cont b q) m

theorem prior_deriv (H : (mk D p L).Valid) (hp : 0 < p) (b : Bool) (m q : ℕ) :
    HasDerivAt (fun y ↦ (mk D y L).moment b m q)
      (m * (mk D p L).moment b (m+1) (q+1)) p := by
  let s := mk D p L
  have ha : HasDerivAt (fun y ↦ 1 - y * D.T L) (-(D.T L)) p := by
    simpa using! (((hasDerivAt_id' p).mul_const (D.T L)).const_sub 1)
  have hu := D.power_path (P := fun y ↦ y) (X := fun _ ↦ L)
    H.prob.1 H.pos (Ici_mem_nhds hp) (hasDerivAt_id' p) ha
    (hasDerivAt_const p L) (s.kernel_cont b q) m
  rw [H.lag_power b (m+1) q, moment_power]
  convert hu using 1
  · rfl
  · dsimp only [s, a]
    ring

theorem prior_w (H : (mk D p L).Valid) (hp : 0 < p) :
    HasDerivAt (fun y ↦ (mk D y L).w) ((mk D p L).moment false 2 1) p := by
  simpa only [moment_w, Nat.cast_one, one_mul] using! prior_deriv H hp false 1 0

theorem prior_J (H : (mk D p L).Valid) (hp : 0 < p) :
    HasDerivAt (fun y ↦ (mk D y L).J) (2 * (mk D p L).moment false 3 1) p := by
  simpa only [moment_J, Nat.cast_ofNat] using! prior_deriv H hp false 2 0

theorem prior_M (H : (mk D p L).Valid) (hp : 0 < p) :
    HasDerivAt (fun y ↦ (mk D y L).M costCurve) (2 * (mk D p L).moment true 3 1) p := by
  simpa only [moment_M, Nat.cast_ofNat] using! prior_deriv H hp true 2 0

end ProphetSeparation.Calibration.Slice
