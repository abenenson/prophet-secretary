module

public import ProphetSeparation.Calibration.PriorAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiation in the crossing coordinate

The upper endpoint of an unweighted reciprocal moment contributes
one. In a cost-weighted moment this term cancels against the moving
endpoint of the cost primitive.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

open Grid Filter
open scoped Topology

variable {D : Drift} {p L : ℝ} {s : Slice}

theorem moment_one (s : Slice) (m : ℕ) :
    s.moment false m 0 = s.D.power s.p s.a (fun _ ↦ 1) m s.L := by
  rw [moment_power, show s.kernel false 0 = fun _ ↦ 1 by ext; simp [kernel, weight]]

theorem split_cost (s : Slice) (hp : 0 ≤ s.p) (ha : 0 < s.a) (m : ℕ) :
    s.moment true m 0 = areaTo costCurve s.L * s.moment false m 0 -
      s.D.power s.p s.a (areaTo costCurve) m s.L := by
  have hc : Continuous (fun z ↦ s.h z ^ m) := (s.D.inv_cont hp ha).pow m
  have hd : Continuous (fun z ↦ areaTo costCurve z * s.h z ^ m) := (areaTo_cont cost_cont).mul hc
  rw [with_cost, plain]
  change areaTo _ _ = _ - areaTo (fun z ↦ areaTo costCurve z * s.h z ^ m) s.L
  unfold areaTo
  rw [← integral_const_mul]
  have hi := integral_sub (a := 0) (b := s.L) (μ := MeasureTheory.volume)
    ((hc.intervalIntegrable _ _).const_mul (areaTo costCurve s.L)) (hd.intervalIntegrable _ _)
  unfold areaTo at hi
  rw [← hi]
  apply integral_congr
  intro z _
  unfold tail areaTo
  ring

theorem time_power (H : (mk D p L).Valid) {f : ℝ → ℝ} (hf : Continuous f) (m : ℕ) :
    HasDerivAt (fun y ↦ D.power p (1 - p * D.T y) f m y)
      (f L + p * D.G L * (m * D.power p (1 - p * D.T L) f (m+1) L)) L := by
  have ha := ((D.T_deriv H.time.1).const_mul p).const_sub 1
  have hu := D.power_path (t := L) (A := fun y ↦ 1 - p * D.T y)
    (P := fun _ ↦ p) (X := fun y ↦ y)
    H.prob.1 H.pos (Eventually.of_forall fun _ ↦ H.prob.1)
    (hasDerivAt_const L p) ha (hasDerivAt_id' L) hf m
  have he : (D.level p (1 - p * D.T L) L)⁻¹ = 1 := (mk D p L).h_end
  simpa only [he, one_pow, mul_one, one_mul, zero_mul, sub_zero, neg_mul,
    sub_neg_eq_add] using hu

theorem time_plain (H : (mk D p L).Valid) (m : ℕ) :
    HasDerivAt (fun y ↦ (mk D p y).moment false m 0)
      (1 + (mk D p L).c * (m * (mk D p L).moment false (m+1) 0)) L := by
  simp only [moment_one]
  exact time_power H (continuous_const (y := (1 : ℝ))) m

theorem time_cost (H : (mk D p L).Valid) (m : ℕ) :
    HasDerivAt (fun y ↦ (mk D p y).moment true m 0)
      (costCurve L * (mk D p L).moment false m 0 +
       (mk D p L).c * (m * (mk D p L).moment true (m+1) 0)) L := by
  have hu := ((areaTo_deriv cost_cont L).mul (time_plain H m)).sub
    (time_power H (areaTo_cont cost_cont) m)
  have hd : Continuous (fun y ↦ 1 - p * D.T y) :=
    continuous_const.sub (continuous_const.mul D.T_cont)
  have he : ∀ᶠ y in 𝓝 L, 0 < 1 - p * D.T y := hd.continuousAt.eventually (lt_mem_nhds H.pos)
  rw [split_cost _ H.prob.1 H.pos (m+1)]
  convert hu.congr_of_eventuallyEq (f₁ := fun y ↦ (mk D p y).moment true m 0) ?_ using 1
  · dsimp only [c, a]
    ring
  filter_upwards [he] with y hy
  exact split_cost (mk D p y) H.prob.1 hy m

theorem time_w (H : (mk D p L).Valid) :
    HasDerivAt (fun y ↦ (mk D p y).w) (1 + (mk D p L).c * (mk D p L).J) L := by
  simpa only [moment_w, moment_J, Nat.cast_one, one_mul, Nat.reduceAdd] using! time_plain H 1

theorem time_J (H : (mk D p L).Valid) :
    HasDerivAt (fun y ↦ (mk D p y).J) (1 + 2 * (mk D p L).c * (mk D p L).K) L := by
  simpa only [moment_J, moment_K, Nat.cast_ofNat, Nat.reduceAdd, ← mul_assoc,
    mul_comm (2 : ℝ) (mk D p L).c] using! time_plain H 2

theorem time_M (H : (mk D p L).Valid) :
    HasDerivAt (fun y ↦ (mk D p y).M costCurve)
      (costCurve L * (mk D p L).J + 2 * (mk D p L).c * (mk D p L).N costCurve) L := by
  simpa only [moment_J, moment_M, moment_N, Nat.cast_ofNat, Nat.reduceAdd, ← mul_assoc,
    mul_comm (2 : ℝ) (mk D p L).c] using! time_cost H 2

end ProphetSeparation.Calibration.Slice
