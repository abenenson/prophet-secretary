module

public import ProphetSeparation.Calibration.Shooting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted primitives and reciprocal powers

Integration by parts removes a nested score integral from the
increment objective. The form with a weight integrated from the
left is also useful when the upper endpoint varies.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open intervalIntegral

/-- Cumulative integral from zero. -/
def areaTo (f : ℝ → ℝ) (z : ℝ) := ∫ x in (0 : ℝ)..z, f x

variable {f g : ℝ → ℝ}

theorem areaTo_zero (f : ℝ → ℝ) : areaTo f 0 = 0 := by simp [areaTo]

theorem areaTo_cont (hf : Continuous f) : Continuous (areaTo f) :=
  continuous_primitive hf.intervalIntegrable _

theorem areaTo_deriv (hf : Continuous f) (z : ℝ) : HasDerivAt (areaTo f) (f z) z :=
  integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem areaTo_sub (hf : Continuous f) (x y : ℝ) :
    areaTo f y - areaTo f x = ∫ t in x..y, f t :=
  sub_eq_of_eq_add' (integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)).symm

theorem areaTo_parts (hf : Continuous f) (hg : Continuous g) (L : ℝ) :
    (∫ z in (0 : ℝ)..L, f z * areaTo g z) =
      areaTo f L * areaTo g L - ∫ z in (0 : ℝ)..L, areaTo f z * g z := by
  have he := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := L) (areaTo_cont hf).continuousOn (areaTo_cont hg).continuousOn
    (fun z _ ↦ areaTo_deriv hf z) (fun z _ ↦ areaTo_deriv hg z)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  rw [areaTo_zero, zero_mul, sub_zero] at he
  rw [he, sub_sub_cancel]

theorem areaTo_exchange (hf : Continuous f) (hg : Continuous g) (L : ℝ) :
    (∫ z in (0 : ℝ)..L, f z * areaTo g z) =
      ∫ z in (0 : ℝ)..L, (areaTo f L - areaTo f z) * g z := by
  rw [areaTo_parts hf hg]
  simp only [sub_mul]
  rw [integral_sub (f := fun z ↦ areaTo f L * g z) (g := fun z ↦ areaTo f z * g z)
    ((hg.intervalIntegrable _ _).const_mul _) (((areaTo_cont hf).mul hg).intervalIntegrable _ _),
    integral_const_mul]
  rfl

namespace Drift

variable (D : Drift) {p a : ℝ}

/-- Second reciprocal moment through z in the mass coordinate. -/
def J (p a : ℝ) := areaTo (fun t ↦ ((D.level p a t)⁻¹) ^ 2)

/-- Third reciprocal moment through z in the mass coordinate. -/
def K (p a : ℝ) := areaTo (fun t ↦ ((D.level p a t)⁻¹) ^ 3)

theorem J_cont (hp : 0 ≤ p) (ha : 0 < a) : Continuous (D.J p a) :=
  areaTo_cont ((D.inv_cont hp ha).pow 2)

theorem K_cont (hp : 0 ≤ p) (ha : 0 < a) : Continuous (D.K p a) :=
  areaTo_cont ((D.inv_cont hp ha).pow 3)

theorem J_deriv (hp : 0 ≤ p) (ha : 0 < a) (z : ℝ) :
    HasDerivAt (D.J p a) (((D.level p a z)⁻¹) ^ 2) z :=
  areaTo_deriv ((D.inv_cont hp ha).pow 2) z

theorem K_deriv (hp : 0 ≤ p) (ha : 0 < a) (z : ℝ) :
    HasDerivAt (D.K p a) (((D.level p a z)⁻¹) ^ 3) z :=
  areaTo_deriv ((D.inv_cont hp ha).pow 3) z

theorem J_nonneg (p a : ℝ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ D.J p a z :=
  integral_nonneg hz fun _ _ ↦ sq_nonneg _

theorem J_power (p a z : ℝ) : D.J p a z = D.power p a (fun _ ↦ 1) 2 z := by
  simp [J, areaTo, power]

theorem K_power (p a z : ℝ) : D.K p a z = D.power p a (fun _ ↦ 1) 3 z := by
  simp [K, areaTo, power]

theorem J_parts (hp : 0 ≤ p) (ha : 0 < a) (hf : Continuous f) (L : ℝ) :
    (∫ z in (0 : ℝ)..L, f z * D.J p a z) =
      areaTo f L * D.J p a L - D.power p a (areaTo f) 2 L :=
  areaTo_parts hf ((D.inv_cont hp ha).pow 2) L

theorem K_parts (hp : 0 ≤ p) (ha : 0 < a) (hf : Continuous f) (L : ℝ) :
    (∫ z in (0 : ℝ)..L, f z * D.K p a z) =
      areaTo f L * D.K p a L - D.power p a (areaTo f) 3 L :=
  areaTo_parts hf ((D.inv_cont hp ha).pow 3) L

end Drift

end ProphetSeparation.Calibration
