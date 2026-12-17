module

public import ProphetSeparation.Calibration.Endpoint
public import ProphetSeparation.Calibration.Parameters
public import ProphetSeparation.Calibration.Decay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right derivative of the comparison factor

The crossing moves to the right when the initial survival increases.
This selects the right derivative of the clock speed even at a knot.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift.Valid

open Set

open Clock intervalIntegral

variable {n : ℕ} {I : Instance n} {v : Selector n} {s : Schedule I v (720 / 1000)}
    {p a w : ℝ} (H : (actual s).Valid p a w)

include H

omit H in
private theorem factor_rule {c w u l j : ℝ} (α r : ℝ)
    (hc : 0 ≤ c) (hw : 0 < w) (hu : 0 < u) (hl : 0 < l) (hj : 0 < j) :
    let m := w / u * j
    let k := w / u ^ 2 * r
    let L := w * u * l
    let du := 1 + c * u * m
    let dc := -α * c * u * m / L
    let dm := m / u - 2 * k
    let dv := (dc * u + c * du) * m + c * u * dm
    ((du * (1 + c * w) + u * (dc * w)) * du - u * (1 + c * w) * dv) / du ^ 2 =
      u * (1 + c * w) / du * (Quadratic.elasticity j r (c * w) α l / u) := by
  dsimp only [Quadratic.elasticity]
  field_simp
  ring

theorem hazard_deriv :
    let D := actual s
    let L := D.meet p a w
    HasDerivWithinAt (fun b ↦ D.hazard p b w)
      (-decay s L * D.hazard p a w * D.terminal p a w * D.J p a L / L) (Ici a) a := by
  have hm : MapsTo (fun b ↦ (actual s).meet p b w) (Ici a)
      (Ici ((actual s).meet p a w)) :=
    fun _ hb ↦ (actual s).meet_mono H.mass.1 H.pos le_rfl hb H.score.1.le
  have hd := (speed_right s H.end_pos).comp a
    ((actual s).meet_initial_deriv H.mass.1 H.pos w).hasDerivWithinAt hm
  convert hd.const_mul p using 1
  · rfl
  · simp only [hazard, actual]
    ring

theorem factor_deriv :
    let D := actual s
    let L := D.meet p a w
    HasDerivWithinAt (fun b ↦ D.factor p b w)
      (D.factor p a w * (D.sensitivity p a w (decay s L) / D.terminal p a w)) (Ici a) a := by
  have hu := ((actual s).terminal_initial_deriv H.mass.1 H.pos H.score.1).hasDerivWithinAt
    (s := Ici a)
  have hm := ((actual s).J_initial_deriv H.mass.1 H.pos w).hasDerivWithinAt (s := Ici a)
  have hc := H.hazard_deriv
  dsimp only at hc
  have hv := ((hc.fun_mul hu).fun_mul hm).const_add 1
  have hd := (hu.fun_mul ((hc.mul_const w).const_add 1)).fun_div hv H.denom_pos.ne'
  convert hd using 1
  · rfl
  · simp only [factor, sensitivity, hazard, H.J_eq, H.K_eq]
    have ht := factor_rule (decay s ((actual s).meet p a w)) ((actual s).r p a w)
      H.hazard_nonneg H.score.1 H.term H.ell_pos H.j_pos
    dsimp only [hazard] at ht
    rw [← H.length_eq] at ht
    exact ht.symm

end ProphetSeparation.Calibration.Drift.Valid
