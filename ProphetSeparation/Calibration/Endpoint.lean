module

public import ProphetSeparation.Calibration.Substitution
public import ProphetSeparation.Calibration.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary compensation for the derivative comparison

The negative moving endpoint is paid for by the integral of the
response. This is the step combining the shape certificate, the
quadratic tests, and the decreasing-ratio tariff comparison.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift

open Set

open intervalIntegral Moment

/-- Terminal slope of survival as a function of mass. -/
def hazard (D : Drift) (p a w : ℝ) := p * D.G (D.meet p a w)

/-- Coefficient of the quadratic moment in the score increment. -/
def factor (D : Drift) (p a w : ℝ) :=
  D.terminal p a w * (1 + D.hazard p a w * w) /
    (1 + D.hazard p a w * D.terminal p a w * D.J p a (D.meet p a w))

/-- Elasticity of the comparison factor for log-slope parameter α. -/
def sensitivity (D : Drift) (p a w α : ℝ) :=
  Quadratic.elasticity (D.j p a w) (D.r p a w) (D.hazard p a w * w) α (D.ell p a w)

/-- The upper bound on the unnormalized increment. -/
def marginal (D : Drift) (C : ℝ → ℝ) (p a w : ℝ) :=
  w * areaTo C (D.meet p a w) -
    D.factor p a w * (∫ z in (0 : ℝ)..D.meet p a w, C z * D.J p a z)

namespace Valid

section

variable {D : Drift} {p a w : ℝ}
variable (H : D.Valid p a w)

include H

theorem end_mem : D.meet p a w ∈ Ioc (0 : ℝ) 1 := ⟨H.end_pos, H.end_le.trans H.score.2⟩

theorem hazard_nonneg : 0 ≤ D.hazard p a w :=
  mul_nonneg H.mass.1 (D.bounds _ H.end_pos.le).1

theorem tau_nonneg : 0 ≤ D.hazard p a w * w := mul_nonneg H.hazard_nonneg H.score.1.le

theorem tau_le : D.hazard p a w * w ≤ 261 / 100 := by
  have h := H.f_le (x := 1) zero_le_one
  rw [driftRate, position_one, mul_right_comm] at h
  exact h

theorem J_pos : 0 < D.J p a (D.meet p a w) := by
  rw [H.J_eq]
  exact mul_pos (div_pos H.score.1 H.term) H.j_pos

theorem denom_pos :
    0 < 1 + D.hazard p a w * D.terminal p a w * D.J p a (D.meet p a w) :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (mul_nonneg H.hazard_nonneg H.term.le) H.J_pos.le)

theorem factor_pos : 0 < D.factor p a w :=
  div_pos (mul_pos H.term (add_pos_of_pos_of_nonneg zero_lt_one H.tau_nonneg)) H.denom_pos

theorem factor_eq :
    D.factor p a w = D.terminal p a w * (1 + D.hazard p a w * w) /
      (1 + D.hazard p a w * w * D.j p a w) := by
  rw [factor, H.J_eq]
  congr 2
  have := H.term
  field_simp

theorem boundary :
    let u := D.terminal p a w
    let m := D.J p a (D.meet p a w)
    let j := D.j p a w
    let T := D.factor p a w
    u * m * (w - T * m) +
      T * (w ^ 2 / u * (j * (j - 1) / (1 + D.hazard p a w * w))) = 0 := by
  dsimp only
  rw [H.factor_eq, H.J_eq]
  have := H.term
  have := H.j_pos
  have := H.hazard_nonneg
  have := H.score.1
  field_simp
  ring

end

open Clock

variable {n : ℕ} {I : Instance n} {v : Selector n} {s : Schedule I v (720 / 1000)}
    {p a w α : ℝ} (H : (actual s).Valid p a w)

include H

theorem response_end (ha : 0 ≤ α)
    (hs : α ≤ 1 - (actual s).hazard p a w * w / (261 / 100)) :
    let D := actual s
    0 ≤ D.response p a (D.sensitivity p a w α / D.terminal p a w) (D.meet p a w) := by
  dsimp only
  rw [response, H.J_eq, H.K_eq]
  have h := (H.range H.tau_nonneg H.tau_le ha hs).elasticity_le
  change (actual s).sensitivity p a w α * (actual s).j p a w ≤ 2 * (actual s).r p a w at h
  have ht := H.term
  have hw := H.score.1
  field_simp
  rw [zero_mul]
  exact mul_nonneg hw.le (sub_nonneg.mpr h)

theorem response_lower (ha : 0 ≤ α)
    (hs : α ≤ 1 - (actual s).hazard p a w * w / (261 / 100)) :
    let D := actual s
    let u := D.terminal p a w
    let j := D.j p a w
    w ^ 2 / u * (j * (j - 1) / (1 + D.hazard p a w * w)) ≤
      ∫ z in (0 : ℝ)..D.meet p a w, D.response p a (D.sensitivity p a w α / u) z := by
  dsimp only
  rw [(actual s).response_integral H.mass.1 H.pos, H.J_integral, H.K_integral]
  have ht := H.term
  refine (mul_le_mul_of_nonneg_left (H.comparison H.tau_nonneg H.tau_le ha hs)
    (by positivity : 0 ≤ w ^ 2 / (actual s).terminal p a w)).trans_eq ?_
  unfold sensitivity j r ell invSurv
  ring

theorem compensate {C : ℝ → ℝ} (hc : Tariff C) (ha : 0 ≤ α)
    (hs : α ≤ 1 - (actual s).hazard p a w * w / (261 / 100)) :
    let D := actual s
    let u := D.terminal p a w
    let L := D.meet p a w
    let T := D.factor p a w
    let e := D.sensitivity p a w α / u
    0 ≤ C L * (u * D.J p a L) * (w - T * D.J p a L) +
      T * (2 * (∫ z in (0 : ℝ)..L, C z * D.K p a z) -
        e * (∫ z in (0 : ℝ)..L, C z * D.J p a z)) := by
  have h := (actual s).weighted_response H.mass.1 H.pos hc H.end_mem (H.response_end ha hs)
  have ht := mul_le_mul_of_nonneg_left (H.response_lower ha hs)
    (hc.nonneg _ ⟨H.end_pos.le, H.end_mem.2⟩)
  have hu := mul_le_mul_of_nonneg_left (ht.trans h) H.factor_pos.le
  have he := congrArg (fun y ↦ C ((actual s).meet p a w) * y) H.boundary
  dsimp only at he hu ⊢
  linarith only [hu, he]

end Valid

end ProphetSeparation.Calibration.Drift
