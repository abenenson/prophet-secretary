module

public import ProphetSeparation.Calibration.Shooting
public import ProphetSeparation.Calibration.Covariance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized score coordinates on a constant-mass arc

Rescale the score interval to one and divide survival by its
terminal value. The logarithmic slope is the elapsed-time speed
times prior mass and the terminal score.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift

open Set

open intervalIntegral

/-- Range needed along the comparison between actual and coalesced survival. -/
structure Valid (D : Drift) (p a w : ℝ) : Prop where
  mass : p ∈ Icc (0 : ℝ) 1
  floor : 7 / 25 ≤ a
  score : w ∈ Ioc (0 : ℝ) 1
  top : D.terminal p a w ≤ 1

/-- Mass position of the normalized score x. -/
def position (D : Drift) (p a w x : ℝ) := D.meet p a (w * x)

/-- Survival divided by its terminal value. -/
def normSurv (D : Drift) (p a w x : ℝ) :=
  D.level p a (D.position p a w x) / D.terminal p a w

/-- Logarithmic derivative of normalized survival. -/
def driftRate (D : Drift) (p a w x : ℝ) := p * w * D.G (D.position p a w x)

namespace Valid

variable {D : Drift} {p a w : ℝ}
variable (H : D.Valid p a w)

include H

theorem pos : 0 < a := lt_of_lt_of_le (by norm_num) H.floor

theorem term : 0 < D.terminal p a w := D.level_pos H.mass.1 H.pos _

theorem end_pos : 0 < D.meet p a w := D.meet_pos H.mass.1 H.pos H.score.1

theorem start_eq : D.start p (D.terminal p a w) w = a :=
  le_antisymm ((D.start_le_iff H.mass.1 H.term H.score.1.le H.pos).mpr le_rfl)
    ((D.le_start_iff H.mass.1 H.term H.score.1.le H.pos).mpr le_rfl)

theorem end_le : D.meet p a w ≤ w := by
  have hi : (∫ _ in (0 : ℝ)..D.meet p a w, (1 : ℝ)) ≤
      D.run p a (D.meet p a w) := by
    refine integral_mono_on H.end_pos.le intervalIntegrable_const
      ((D.inv_cont H.mass.1 H.pos).intervalIntegrable _ _) ?_
    intro x hx
    exact (one_le_inv₀ (D.level_pos H.mass.1 H.pos x)).mpr
      ((D.level_mono H.mass.1 a hx.2).trans H.top)
  simpa [D.run_meet H.mass.1 H.pos] using hi

theorem position_cont : Continuous (D.position p a w) :=
  (D.meet_cont H.mass.1 H.pos).comp (continuous_const.mul continuous_id)

theorem position_zero : D.position p a w 0 = 0 := by
  rw [position, mul_zero, D.meet_zero H.mass.1 H.pos]

omit H in
theorem position_one : D.position p a w 1 = D.meet p a w := by rw [position, mul_one]

theorem position_mono : StrictMono (D.position p a w) := fun _ _ h ↦
  D.meet_strict H.mass.1 H.pos (mul_lt_mul_of_pos_left h H.score.1)

theorem position_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ D.position p a w x :=
  H.position_zero.symm.trans_le (H.position_mono.monotone hx)

theorem b_pos (x : ℝ) : 0 < D.normSurv p a w x :=
  div_pos (D.level_pos H.mass.1 H.pos _) H.term

theorem b_one : D.normSurv p a w 1 = 1 := by
  rw [normSurv, position_one]
  exact div_self H.term.ne'

theorem b_zero : D.normSurv p a w 0 = a / D.terminal p a w := by
  rw [normSurv, H.position_zero, D.level_zero]

theorem b_cont : Continuous (D.normSurv p a w) :=
  ((D.level_cont p a).comp H.position_cont).div_const _

theorem b_mono : Monotone (D.normSurv p a w) := fun _ _ h ↦
  div_le_div_of_nonneg_right (D.level_mono H.mass.1 _ (H.position_mono.monotone h)) H.term.le

theorem f_cont : ContinuousOn (D.driftRate p a w) (Ici 0) :=
  continuousOn_const.mul (D.cont.comp H.position_cont.continuousOn fun _ hx ↦
    H.position_nonneg hx)

theorem f_anti : AntitoneOn (D.driftRate p a w) (Ici 0) := fun _ hx _ hy h ↦
  mul_le_mul_of_nonneg_left (D.anti (H.position_nonneg hx) (H.position_nonneg hy)
    (H.position_mono.monotone h)) (mul_nonneg H.mass.1 H.score.1.le)

theorem f_le {x : ℝ} (hx : 0 ≤ x) : D.driftRate p a w x ≤ 261 / 100 := by
  have h := D.bounds _ (H.position_nonneg hx)
  have hw := (mul_le_of_le_one_left H.score.1.le H.mass.2).trans H.score.2
  exact (mul_le_of_le_one_left h.1 hw).trans h.2

theorem position_deriv (x : ℝ) :
    HasDerivAt (D.position p a w) (w * D.terminal p a w * D.normSurv p a w x) x := by
  have ht := H.term
  convert (D.meet_deriv H.mass.1 H.pos (w * x)).comp x ((hasDerivAt_id' x).const_mul w) using 1
  · rfl
  · unfold normSurv position
    field_simp

theorem b_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (D.normSurv p a w) (D.driftRate p a w x * D.normSurv p a w x) x := by
  have h := D.T_deriv (H.position_zero.symm.trans_lt (H.position_mono hx))
  have hd := (((h.comp x (H.position_deriv x)).const_mul p).const_add a).div_const
    (D.terminal p a w)
  convert hd using 1
  · rfl
  · unfold driftRate
    have := H.term
    field_simp

theorem position_eq (x : ℝ) :
    D.position p a w x = w * D.terminal p a w * ∫ y in (0 : ℝ)..x, D.normSurv p a w y := by
  have ht := integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun y _ ↦ H.position_deriv y)
    ((continuous_const.mul H.b_cont).intervalIntegrable _ _)
  rwa [integral_const_mul, H.position_zero, sub_zero, eq_comm] at ht

theorem growth : Moment.Growth (D.normSurv p a w) := by
  intro x hx y _ hxy
  have hc := (H.f_cont.mono (show Icc x y ⊆ Ici 0 from fun _ ht ↦ hx.1.trans ht.1))
  have hi : IntervalIntegrable (fun z ↦ D.driftRate p a w z * D.normSurv p a w z)
      MeasureTheory.volume x y := (hc.mul H.b_cont.continuousOn).intervalIntegrable_of_Icc hxy
  have he := integral_eq_sub_of_hasDerivAt_of_le hxy H.b_cont.continuousOn
    (fun z hz ↦ H.b_deriv (hx.1.trans_lt hz.1)) hi
  rw [← he, ← integral_const_mul]
  refine integral_mono_on hxy hi ((H.b_cont.intervalIntegrable _ _).const_mul _) ?_
  intro z hz
  exact mul_le_mul_of_nonneg_right (H.f_le (hx.1.trans hz.1)) (H.b_pos z).le

theorem log_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ Real.log ((D.normSurv p a w y)⁻¹)) (-D.driftRate p a w x) x := by
  have hd := ((H.b_deriv hx).log (H.b_pos x).ne').neg
  simpa only [Real.log_inv, mul_div_cancel_right₀ _ (H.b_pos x).ne'] using! hd

theorem log_cont :
    Continuous (fun y ↦ Real.log ((D.normSurv p a w y)⁻¹)) :=
  (H.b_cont.inv₀ (fun x ↦ (H.b_pos x).ne')).log (fun x ↦ inv_ne_zero (H.b_pos x).ne')

theorem envelope : Moment.Envelope (fun x ↦ (D.normSurv p a w x)⁻¹) := by
  refine ⟨(H.b_cont.inv₀ (fun x ↦ (H.b_pos x).ne')).continuousOn,
    fun x _ ↦ inv_pos.mpr (H.b_pos x), fun x _ _ _ h ↦ inv_anti₀ (H.b_pos x) (H.b_mono h),
    by simp [H.b_one], ?_⟩
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) H.log_cont.continuousOn
  · rw [interior_Icc]
    exact fun _ hx ↦ (H.log_deriv hx.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(H.log_deriv hx.1).deriv, (H.log_deriv hy.1).deriv]
    exact neg_le_neg (H.f_anti hx.1.le hy.1.le hxy)

theorem tail_log {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.log ((D.normSurv p a w x)⁻¹) = ∫ y in x..1, D.driftRate p a w y := by
  have hc := H.f_cont.mono (show Icc x 1 ⊆ Ici 0 from fun _ ht ↦ hx.1.trans ht.1)
  have he := integral_eq_sub_of_hasDerivAt_of_le hx.2 H.log_cont.continuousOn
    (fun z hz ↦ H.log_deriv (hx.1.trans_lt hz.1)) (hc.neg.intervalIntegrable_of_Icc hx.2)
  simpa only [integral_neg, H.b_one, inv_one, Real.log_one, zero_sub, neg_inj] using he.symm

end Valid

end ProphetSeparation.Calibration.Drift
