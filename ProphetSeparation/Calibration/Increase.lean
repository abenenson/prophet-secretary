module

public import ProphetSeparation.Calibration.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The marginal payment increases with initial survival

The weighted quadratic moment has a moving-endpoint derivative and
a cubic correction. Compare the two before integrating in the initial
survival, using the right derivative at speed knots.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift.Valid

open Set

open Clock intervalIntegral

open Filter
open scoped Topology

variable {C : ℝ → ℝ}

variable {n : ℕ} {I : Instance n} {v : Selector n} {s : Schedule I v (720 / 1000)}
    {p a w : ℝ} (H : (actual s).Valid p a w)

include H

theorem weighted_J_deriv (hc : Continuous C) :
    let D := actual s
    let L := D.meet p a w
    let u := D.terminal p a w
    HasDerivAt (fun b ↦ ∫ z in (0 : ℝ)..D.meet p b w, C z * D.J p b z)
      (C L * (u * D.J p a L) * D.J p a L - 2 * ∫ z in (0 : ℝ)..L, C z * D.K p a z) a := by
  let D := actual s
  let L := D.meet p a w
  have hl := D.meet_initial_deriv H.mass.1 H.pos w
  have hf := (areaTo_deriv hc L).comp a hl
  have hm := D.J_initial_deriv H.mass.1 H.pos w
  have ht := (hf.fun_mul hm).fun_sub (D.power_initial_deriv H.mass.1 H.pos (areaTo_cont hc) 2 w)
  have he : HasDerivAt (fun b ↦ areaTo C (D.meet p b w) * D.J p b (D.meet p b w) -
      D.power p b (areaTo C) 2 (D.meet p b w))
      (C L * (D.terminal p a w * D.J p a L) * D.J p a L -
        2 * ∫ z in (0 : ℝ)..L, C z * D.K p a z) a := by
    convert ht using 1
    · rfl
    rw [D.K_parts H.mass.1 H.pos hc]
    have hu : 0 < D.terminal p a w := H.term
    simp only [Function.comp_apply, Nat.cast_ofNat, L]
    field_simp
    ring
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds H.pos] with b hb using D.J_parts H.mass.1 hb hc _

theorem marginal_cont (hc : Continuous C) :
    ContinuousAt (fun b ↦ (actual s).marginal C p b w) a := by
  have hl := ((actual s).meet_initial_deriv H.mass.1 H.pos w).continuousAt
  have hf := (areaTo_cont hc).continuousAt.comp hl
  have hc' := (speed_cont s).continuousAt (Ici_mem_nhds H.end_pos)
  have hh : ContinuousAt (fun b ↦ (actual s).hazard p b w) a :=
    continuousAt_const.mul (hc'.comp (f := fun b ↦ (actual s).meet p b w) hl)
  have hu := ((actual s).terminal_initial_deriv H.mass.1 H.pos H.score.1).continuousAt
  have hm := ((actual s).J_initial_deriv H.mass.1 H.pos w).continuousAt
  have ht : ContinuousAt (fun b ↦ (actual s).factor p b w) a :=
    (hu.mul (continuousAt_const.add (hh.mul continuousAt_const))).div
      (continuousAt_const.add ((hh.mul hu).mul hm)) H.denom_pos.ne'
  exact (continuousAt_const.mul hf).sub (ht.mul (H.weighted_J_deriv hc).continuousAt)

theorem marginal_right (hc : Tariff C) :
    ∃ y : ℝ, HasDerivWithinAt (fun b ↦ (actual s).marginal C p b w) y (Ici a) a ∧ 0 ≤ y := by
  have hL := (actual s).meet_initial_deriv H.mass.1 H.pos w
  have hF := ((areaTo_deriv hc.cont _).comp a hL).const_mul w
  have hM := H.weighted_J_deriv hc.cont
  have hT := H.factor_deriv
  dsimp only at hM hT
  have hd := hF.hasDerivWithinAt.fun_sub (hT.fun_mul hM.hasDerivWithinAt)
  refine ⟨_, hd, ?_⟩
  have hs := decay_le s H.end_pos.le H.mass.2 ⟨H.score.1.le, H.score.2⟩
  have h := H.compensate hc (decay_nonneg s H.end_pos.le) hs
  dsimp only [Function.comp_apply] at h ⊢
  linarith only [h]

/-- The endpoint with no residual tail has the largest marginal payment. -/
theorem marginal_le (hc : Tariff C) :
    (actual s).marginal C p a w ≤
      (actual s).marginal C p ((actual s).start p 1 w) w := by
  let D := actual s
  let b := D.start p 1 w
  let f := fun x ↦ D.marginal C p x w
  have hb : a ≤ b :=
    (D.le_start_iff H.mass.1 zero_lt_one H.score.1.le H.pos).mpr H.top
  have hV (x : ℝ) (hx : x ∈ Icc a b) : D.Valid p x w :=
    ⟨H.mass, H.floor.trans hx.1, H.score,
      (D.le_start_iff H.mass.1 zero_lt_one H.score.1.le (H.pos.trans_le hx.1)).mp hx.2⟩
  have hF : ContinuousOn f (Icc a b) :=
    fun x hx ↦ ((hV x hx).marginal_cont hc.cont).continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ Ico a b) :
      ∃ y : ℝ, HasDerivWithinAt f y (Ici x) x ∧ 0 ≤ y :=
    (hV x ⟨hx.1, hx.2.le⟩).marginal_right hc
  choose! d hd₁ hd₂ using hd
  exact image_le_of_deriv_right_le_deriv_boundary
    (continuousOn_const (c := f a)) (fun x _ ↦ hasDerivWithinAt_const x (Ici x) (f a))
    le_rfl hF hd₁ hd₂ ⟨hb, le_rfl⟩

end ProphetSeparation.Calibration.Drift.Valid
