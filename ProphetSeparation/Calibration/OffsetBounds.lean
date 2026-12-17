module

public import ProphetSeparation.Calibration.ActualMoment
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibrated offsets and second moment fee

Bound the constant deduction, then center the remaining cubic
term. A lower bound on the actual second moment limits the
price coefficient for every point of the rectangle.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Box Slice

variable {a : Calc} {v : Rates} {s t : Slice}

namespace State

variable (H : State a v s t)
include H

theorem deduction : value a.u ≤ s.c * s.M costCurve / (1 + s.c * s.J) := by
  have hh := point_fits a.cl
  have h := ((hh.mul H.core.M).div (one_box.add (hh.mul H.core.J)) H.creditOK).1
  have hl := value_nonneg H.cl_nn
  have hj := H.move.nom.J_pos
  have hc := H.move.nom.c_nonneg
  have hm := H.move.nom.M_nonneg cost_cont (fun x _ ↦ cost_nonneg x)
  change value a.u ≤ value a.cl * s.M costCurve / (1 + value a.cl * s.J) at h
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right H.cl hm]

theorem net : value a.net ≤ s.N costCurve - value a.u * s.K := by
  have h : s.Offsets costCurve (value a.u)
      (2 * (s.N costCurve - value a.u * s.K) / s.J) :=
    ⟨H.move.nom, cost_cont, fun x _ ↦ cost_nonneg x, value_nonneg H.u_nn, H.deduction,
      (div_mul_cancel₀ _ H.move.nom.J_pos.ne').le⟩
  rw [Calc.net, value_mono.map_max, value_zero]
  exact max_le h.cubic_nonneg (H.core.N.sub ((point_fits a.u).mul H.core.K) H.cubicOK).1

theorem offsets : s.Offsets costCurve (value a.u) (value a.offset) := by
  refine ⟨H.move.nom, cost_cont, fun x _ ↦ cost_nonneg x, value_nonneg H.u_nn, H.deduction, ?_⟩
  have h : value a.centered.lo ≤ 2 * value a.net / s.J :=
    ((two_box.mul (point_fits a.net)).div H.core.J H.centeredOK).1
  have he : value a.offset ≤ value a.centered.lo := value_mono (min_le_left _ _)
  exact ((le_div_iff₀ H.move.nom.J_pos).mp (he.trans h)).trans
    (mul_le_mul_of_nonneg_left H.net (by norm_num))

theorem beta : t.beta s.c ≤ val v.bound := by
  have h₀ := value_nonneg H.cl_nn
  have h₁ := H.move.nom.c_nonneg
  have h₂ := H.move.nom.w_pos
  have h₃ := j1_nonneg (a := a)
  have hc := H.move.act.beta_anti h₀ h₁ H.cl
  change t.beta s.c ≤ (1 / t.w + value a.cl) / (1 + value a.cl * t.J) at hc
  rw [H.move.score] at hc
  have hh := point_fits a.cl
  have hb : (1 / s.w + value a.cl) / (1 + value a.cl * value a.j1) ≤ value a.bound.hi :=
    (((one_box.div H.core.w).add hh).div (one_box.add (hh.mul (point_fits a.j1))) H.boundOK).2
  refine hc.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left H.j1 h₀))).trans (hb.trans ?_))
  exact (value_mono H.bound_le).trans_eq (value_nat _)


end State

end ProphetSeparation.Calibration.Grid
