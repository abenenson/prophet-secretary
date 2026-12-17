module

public import ProphetSeparation.Calibration.PriorSecond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvature in the crossing coordinate

On each open time cell the two polygon slopes are constant.
The first derivative of the score is the denominator in the
price formula. Its derivative and those of the two second moments
use only the moments at the same crossing.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

open Grid Filter
open scoped Topology

variable {D : Drift} {p L : ℝ} {s : Slice}

theorem time_K (H : (mk D p L).Valid) :
    HasDerivAt (fun y ↦ (mk D p y).K)
      (1 + 3 * (mk D p L).c * (mk D p L).fourth) L := by
  simpa only [moment_K, moment_fourth, Nat.cast_ofNat, Nat.reduceAdd, ← mul_assoc,
    mul_comm (3 : ℝ) (mk D p L).c] using! time_plain H 3

theorem time_N (H : (mk D p L).Valid) :
    HasDerivAt (fun y ↦ (mk D p y).N costCurve)
      (costCurve L * (mk D p L).K + 3 * (mk D p L).c * (mk D p L).fourthCost) L := by
  simpa only [moment_K, moment_N, moment_fourthCost, Nat.cast_ofNat, Nat.reduceAdd, ← mul_assoc,
    mul_comm (3 : ℝ) (mk D p L).c] using! time_cost H 3

theorem time_price_cont (H : (mk D p L).Valid) (σ : ℝ) :
    ContinuousWithinAt (fun y ↦ (mk D p y).adjustedPrice σ) (Ici 0) L :=
  adjusted_cont (f := fun y ↦ mk D p y) H σ
    (time_w H).continuousAt.continuousWithinAt (time_J H).continuousAt.continuousWithinAt
    (time_M H).continuousAt.continuousWithinAt (continuousWithinAt_const.mul (D.cont L H.time.1.le))
    continuousWithinAt_const continuousWithinAt_id

theorem time_second {u v : ℝ} (hv : ∀ᶠ y in 𝓝 L, (mk D p y).Valid)
    (hu : ∀ᶠ y in 𝓝 L, HasDerivAt D.G u y) (hc : HasDerivAt costCurve v L) :
    Direction (fun y ↦ mk D p y) L ((mk D p L).data.alongTime (p * u) v) := by
  have H := hv.self_of_nhds
  have hd (y : ℝ) (hy : HasDerivAt D.G u y) :
      HasDerivAt (fun z ↦ (mk D p z).c) (p * u) y := hy.const_mul p
  have hD := hd L hu.self_of_nhds
  have hw : Twice (fun y ↦ (mk D p y).w) (1 + (mk D p L).c * (mk D p L).J)
      (p * u * (mk D p L).J + (mk D p L).c * (1 + 2 * (mk D p L).c * (mk D p L).K)) L := by
    refine Twice.of_formula (g := fun z ↦ 1 + (mk D p z).c * (mk D p z).J) ?_ rfl ?_
    · filter_upwards [hv] with y hy using time_w hy
    exact (hD.mul (time_J H)).const_add 1
  refine ⟨H, hw, ?_, ?_, ?_, ?_, ?_⟩
  · refine Twice.of_formula (g := fun z ↦ 1 + 2 * (mk D p z).c * (mk D p z).K) ?_ rfl ?_
    · filter_upwards [hv] with y hy using time_J hy
    refine (((hD.const_mul 2).mul (time_K H)).const_add 1).congr_deriv ?_
    rfl
  · refine Twice.of_formula (g := fun z ↦ costCurve z * (mk D p z).J +
      2 * (mk D p z).c * (mk D p z).N costCurve) ?_ rfl ?_
    · filter_upwards [hv] with y hy using time_M hy
    refine ((hc.mul (time_J H)).fun_add ((hD.const_mul 2).mul (time_N H))).congr_deriv ?_
    dsimp only [Core.alongTime, data, Core.c, c]
    ring
  · exact Twice.of_formula (g := fun _ ↦ p * u) (hu.mono hd) rfl (hasDerivAt_const L _)
  · have hr := (Twice.const (1-p) L).mul hw
    refine ⟨_, hr.congr rfl ?_⟩
    dsimp only [Core.alongTime, data, Core.c, c]
    ring
  exact ⟨_, Twice.of_formula (g := costCurve)
    (Eventually.of_forall (areaTo_deriv cost_cont)) rfl hc⟩

end ProphetSeparation.Calibration.Slice
