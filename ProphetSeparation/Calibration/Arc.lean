module

public import ProphetSeparation.Calibration.Drift
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The initial arc in mass coordinates

Before the next score is met, the survival is affine in elapsed time.
Its reciprocal integrates to the label's score coordinate. The inverse
exists at every nonnegative score by logarithmic comparison.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift

open Set

open intervalIntegral

variable (D : Drift) {p a w L z : ℝ}

/-- Survival before the first crossing. -/
def level (p a z : ℝ) := a + p * D.T z

/-- Score accumulated up to mass coordinate z. -/
def run (p a z : ℝ) := ∫ t in (0 : ℝ)..z, (D.level p a t)⁻¹

theorem level_zero (p a : ℝ) : D.level p a 0 = a := by simp [level, D.T_zero]

theorem level_cont (p a : ℝ) : Continuous (D.level p a) :=
  continuous_const.add (continuous_const.mul D.T_cont)

theorem level_mono (hp : 0 ≤ p) (a : ℝ) : Monotone (D.level p a) :=
  fun _ _ h ↦ add_le_add_right (mul_le_mul_of_nonneg_left (D.T_mono h) hp) _

theorem level_pos (hp : 0 ≤ p) (ha : 0 < a) (z : ℝ) : 0 < D.level p a z :=
  add_pos_of_pos_of_nonneg ha (mul_nonneg hp (D.T_nonneg z))

theorem inv_cont (hp : 0 ≤ p) (ha : 0 < a) : Continuous (fun t ↦ (D.level p a t)⁻¹) :=
  (D.level_cont p a).inv₀ fun t ↦ (D.level_pos hp ha t).ne'

theorem run_zero (p a : ℝ) : D.run p a 0 = 0 := by simp [run]

theorem run_cont (hp : 0 ≤ p) (ha : 0 < a) : Continuous (D.run p a) :=
  continuous_primitive (D.inv_cont hp ha).intervalIntegrable 0

theorem run_deriv (hp : 0 ≤ p) (ha : 0 < a) (z : ℝ) :
    HasDerivAt (D.run p a) (D.level p a z)⁻¹ z :=
  integral_hasDerivAt_right ((D.inv_cont hp ha).intervalIntegrable _ _)
    (D.inv_cont hp ha).aestronglyMeasurable.stronglyMeasurableAtFilter
    (D.inv_cont hp ha).continuousAt

theorem run_strict (hp : 0 ≤ p) (ha : 0 < a) : StrictMono (D.run p a) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(D.run_deriv hp ha x).deriv]
  exact inv_pos.mpr (D.level_pos hp ha x)

theorem run_sub (hp : 0 ≤ p) (ha : 0 < a) (x y : ℝ) :
    D.run p a y - D.run p a x = ∫ t in x..y, (D.level p a t)⁻¹ := by
  exact sub_eq_of_eq_add' (integral_add_adjacent_intervals
    ((D.inv_cont hp ha).intervalIntegrable _ _) ((D.inv_cont hp ha).intervalIntegrable _ _)).symm

theorem log_le (hp : 0 ≤ p) (ha : 0 < a) (hz : 0 ≤ z) :
    (Real.log (a + (1 + 3 * p) * z) - Real.log a) / (1 + 3 * p) ≤ D.run p a z := by
  let c := 1 + 3 * p
  have hc : 0 < c := by unfold c; positivity
  have ht (x : ℝ) (hx : x ∈ Icc (0 : ℝ) z) : 0 < a + c * x :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hc.le hx.1)
  have hi : IntervalIntegrable (fun x ↦ (a + c * x)⁻¹) MeasureTheory.volume 0 z :=
    (ContinuousOn.inv₀ (by fun_prop) (fun x hx ↦ (ht x hx).ne')).intervalIntegrable_of_Icc hz
  have hd (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) z) :
      HasDerivAt (fun t ↦ Real.log (a + c * t) / c) (a + c * x)⁻¹ x := by
    rw [uIcc_of_le hz] at hx
    convert ((((hasDerivAt_id' x).const_mul c).const_add a).log (ht x hx).ne').div_const c using 1
    field_simp
  have h := integral_eq_sub_of_hasDerivAt hd hi
  rw [mul_zero, add_zero, ← sub_div] at h
  refine h.symm.trans_le (integral_mono_on hz hi ((D.inv_cont hp ha).intervalIntegrable _ _) ?_)
  intro x hx
  apply inv_anti₀ (D.level_pos hp ha _)
  unfold level c
  linarith only [mul_le_mul_of_nonneg_left (D.T_le hx.1) hp, hx.1, mul_nonneg hp hx.1]

theorem run_reaches (hp : 0 ≤ p) (ha : 0 < a) (hw : 0 ≤ w) :
    ∃ z, 0 ≤ z ∧ D.run p a z = w := by
  let c := 1 + 3 * p
  have hc : 0 < c := by unfold c; positivity
  let z := Real.exp (c * w + Real.log a) / c
  have hz : 0 ≤ z := by unfold z; positivity
  have hl : w ≤ D.run p a z := by
    refine le_trans ?_ (D.log_le hp ha hz)
    change w ≤ (Real.log (a + c * z) - Real.log a) / c
    have ht : Real.exp (c * w + Real.log a) ≤ a + c * z := by
      unfold z
      rw [mul_div_cancel₀ _ hc.ne']
      exact le_add_of_nonneg_left ha.le
    have hu := Real.log_le_log (Real.exp_pos _) ht
    rw [Real.log_exp] at hu
    rw [le_div_iff₀ hc]
    linarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hz (D.run_cont hp ha).continuousOn
    (show w ∈ Icc _ _ from ⟨(D.run_zero _ _).trans_le hw, hl⟩)
  exact ⟨x, hx.1, he⟩

theorem run_surj (hp : 0 ≤ p) (ha : 0 < a) : Function.Surjective (D.run p a) := by
  intro w
  rcases le_total 0 w with hw | hw
  · obtain ⟨x, _, h⟩ := D.run_reaches hp ha hw
    exact ⟨x, h⟩
  refine ⟨w * a, ?_⟩
  have he : w * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw ha.le
  unfold run
  calc
    _ = ∫ _ in (0 : ℝ)..w * a, a⁻¹ := by
      apply integral_congr
      rw [uIcc_of_ge he]
      intro x hx
      simp [level, D.left x hx.2]
    _ = w := by rw [integral_const, smul_eq_mul, sub_zero, mul_inv_cancel_right₀ ha.ne']

/-- Mass coordinate at a specified score. -/
def meet (p a w : ℝ) : ℝ := Function.invFun (D.run p a) w

theorem run_meet (hp : 0 ≤ p) (ha : 0 < a) (w : ℝ) :
    D.run p a (D.meet p a w) = w :=
  Function.rightInverse_invFun (D.run_surj hp ha) w

theorem meet_run (hp : 0 ≤ p) (ha : 0 < a) (z : ℝ) :
    D.meet p a (D.run p a z) = z :=
  Function.leftInverse_invFun (D.run_strict hp ha).injective z

theorem meet_strict (hp : 0 ≤ p) (ha : 0 < a) : StrictMono (D.meet p a) := by
  intro x y h
  apply (D.run_strict hp ha).lt_iff_lt.mp
  rwa [D.run_meet hp ha, D.run_meet hp ha]

theorem meet_zero (hp : 0 ≤ p) (ha : 0 < a) : D.meet p a 0 = 0 := by
  simpa [D.run_zero] using D.meet_run hp ha 0

theorem meet_nonneg (hp : 0 ≤ p) (ha : 0 < a) (hw : 0 ≤ w) : 0 ≤ D.meet p a w :=
  (D.meet_zero hp ha).symm.trans_le ((D.meet_strict hp ha).monotone hw)

theorem meet_pos (hp : 0 ≤ p) (ha : 0 < a) (hw : 0 < w) : 0 < D.meet p a w :=
  (D.meet_zero hp ha).symm.trans_lt (D.meet_strict hp ha hw)

theorem meet_cont (hp : 0 ≤ p) (ha : 0 < a) : Continuous (D.meet p a) :=
  (show ℝ ≃o ℝ from
    { toFun := D.meet p a
      invFun := D.run p a
      left_inv := D.run_meet hp ha
      right_inv := D.meet_run hp ha
      map_rel_iff' := (D.meet_strict hp ha).le_iff_le }).continuous

theorem meet_deriv (hp : 0 ≤ p) (ha : 0 < a) (w : ℝ) :
    HasDerivAt (D.meet p a) (D.level p a (D.meet p a w)) w := by
  have h := D.run_deriv hp ha (D.meet p a w)
  have hd := inv_pos.mpr (D.level_pos hp ha (D.meet p a w))
  simpa only [inv_inv] using HasDerivAt.of_local_left_inverse (D.meet_cont hp ha).continuousAt
    h hd.ne' (Filter.Eventually.of_forall (D.run_meet hp ha))

end ProphetSeparation.Calibration.Drift
