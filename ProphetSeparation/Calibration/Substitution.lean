module

public import ProphetSeparation.Calibration.ArcProfile
public import ProphetSeparation.Calibration.Primitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverse moments in the original mass coordinate

Substitution through the inverse score gives both reciprocal moments
and both integrated moments. The tail of normalized survival is the
remaining distance to the crossing up to a common constant.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift

open Set

open intervalIntegral Moment

/-- Normalized inverse survival. -/
def invSurv (D : Drift) (p a w x : ℝ) := (D.normSurv p a w x)⁻¹

/-- First inverse survival moment in normalized score time. -/
def j (D : Drift) (p a w : ℝ) := mean (D.invSurv p a w)

/-- Second inverse survival moment in normalized score time. -/
def r (D : Drift) (p a w : ℝ) := mean (fun x ↦ D.invSurv p a w x ^ 2)

/-- Mean normalized survival. -/
def ell (D : Drift) (p a w : ℝ) := mean (D.normSurv p a w)

namespace Valid

variable {D : Drift} {p a w : ℝ}
variable (H : D.Valid p a w)

include H

theorem j_one : 1 ≤ D.j p a w := H.envelope.one_le

theorem j_pos : 0 < D.j p a w := zero_lt_one.trans_le H.j_one

theorem ell_pos : 0 < D.ell p a w := by
  have hp := H.b_pos 0
  refine hp.trans_le ((mean_const _).symm.trans_le ?_)
  exact mean_mono continuousOn_const H.b_cont.continuousOn fun _ hx ↦ H.b_mono hx.1

theorem r_pos : 0 < D.r p a w := (pow_pos H.j_pos 2).trans_le H.envelope.variance

theorem length_eq : D.meet p a w = w * D.terminal p a w * D.ell p a w :=
  position_one.symm.trans (H.position_eq 1)

theorem length_sub (x : ℝ) :
    D.meet p a w - D.position p a w x =
      w * D.terminal p a w * tail (D.normSurv p a w) x := by
  rw [H.length_eq, H.position_eq x, ← mul_sub, ell]
  exact congrArg (_ * ·) (areaTo_sub H.b_cont x 1)

theorem change_var {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z in (0 : ℝ)..D.meet p a w, f z) =
      mean (fun x ↦ f (D.position p a w x) *
        (w * D.terminal p a w * D.normSurv p a w x)) := by
  have he := integral_comp_mul_deriv (a := 0) (b := 1)
    (fun x _ ↦ H.position_deriv x) (continuous_const.mul H.b_cont).continuousOn hf
  rw [H.position_zero, position_one] at he
  exact he.symm

theorem level_eq (x : ℝ) :
    D.level p a (D.position p a w x) = D.terminal p a w * D.normSurv p a w x :=
  (mul_div_cancel₀ _ H.term.ne').symm

theorem J_eq : D.J p a (D.meet p a w) = w / D.terminal p a w * D.j p a w := by
  unfold J areaTo j
  rw [H.change_var (f := fun t ↦ ((D.level p a t)⁻¹) ^ 2) ((D.inv_cont H.mass.1 H.pos).pow 2),
    ← mean_mul]
  apply congrArg mean
  ext x
  simp only [H.level_eq, invSurv]
  have := H.term
  have := H.b_pos x
  field_simp

theorem K_eq : D.K p a (D.meet p a w) = w / D.terminal p a w ^ 2 * D.r p a w := by
  unfold K areaTo r
  rw [H.change_var (f := fun t ↦ ((D.level p a t)⁻¹) ^ 3) ((D.inv_cont H.mass.1 H.pos).pow 3),
    ← mean_mul]
  apply congrArg mean
  ext x
  simp only [H.level_eq, invSurv]
  have := H.term
  have := H.b_pos x
  field_simp

theorem twice {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z in (0 : ℝ)..D.meet p a w, areaTo f z) =
    mean (fun x ↦ (D.meet p a w - D.position p a w x) * f (D.position p a w x) *
      (w * D.terminal p a w * D.normSurv p a w x)) := by
  have he := areaTo_exchange (continuous_const (y := (1 : ℝ))) hf (D.meet p a w)
  have ht (z : ℝ) : areaTo (fun _ ↦ 1) z = z := by simp [areaTo]
  simp only [one_mul, ht] at he
  rw [he]
  exact H.change_var ((continuous_const.sub continuous_id).mul hf)

theorem J_integral :
    (∫ z in (0 : ℝ)..D.meet p a w, D.J p a z) =
      w ^ 2 * mean (fun x ↦ D.invSurv p a w x * tail (D.normSurv p a w) x) := by
  unfold J
  rw [H.twice (f := fun t ↦ ((D.level p a t)⁻¹) ^ 2) ((D.inv_cont H.mass.1 H.pos).pow 2),
    ← mean_mul]
  apply congrArg mean
  ext x
  simp only [H.length_sub, H.level_eq, invSurv]
  have := H.term
  have := H.b_pos x
  field_simp

theorem K_integral :
    (∫ z in (0 : ℝ)..D.meet p a w, D.K p a z) =
      w ^ 2 / D.terminal p a w *
        mean (fun x ↦ D.invSurv p a w x ^ 2 * tail (D.normSurv p a w) x) := by
  unfold K
  rw [H.twice (f := fun t ↦ ((D.level p a t)⁻¹) ^ 3) ((D.inv_cont H.mass.1 H.pos).pow 3),
    ← mean_mul]
  apply congrArg mean
  ext x
  simp only [H.length_sub, H.level_eq, invSurv]
  have := H.term
  have := H.b_pos x
  field_simp

end Valid

end ProphetSeparation.Calibration.Drift
