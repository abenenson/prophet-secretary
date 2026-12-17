module

public import ProphetSeparation.Calibration.Delay
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bounds on the shifted second moment

Combine the quadratic variance bound with an estimate for the
change of the gap. The latter uses monotonicity of the difference
of successive moments between the two diagonal corners.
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

theorem w_le : value a.s.w.lo ≤ t.w := by
  rw [H.move.score]
  exact (H.core.w H.wOK).1

theorem square : value a.square.lo ≤ t.J := by
  have hu := (((H.core.w.mul H.core.w).div (H.length_fit.add (point_fits a.S))) H.squareOK).1
  change value a.square.lo ≤ s.w * s.w / (s.L + value a.S) at hu
  have hL : t.L ≤ s.L + value a.S := sub_le_iff_le_add'.mp H.delay
  refine hu.trans ((div_le_iff₀ (H.move.act.time.1.trans_le hL)).mpr ?_)
  rw [mul_comm t.J, ← sq]
  exact H.move.J_square.trans (mul_le_mul_of_nonneg_right hL H.move.act.J_pos.le)

theorem deviation : value a.deviation.lo ≤ t.J := by
  have h := (((H.core.J.sub (point_fits a.S)).sub
    (((two_box.mul H.core.p).mul missing_fit).mul (H.core.K.sub H.core.J))) H.devOK).1
  exact h.trans ((sub_le_sub (sub_le_sub le_rfl H.delay) le_rfl).trans H.move.J_lower)

theorem j0 : value a.j0 ≤ t.J := by
  rw [Calc.j0, value_mono.map_max, value_mono.map_max]
  exact max_le (max_le (H.w_le.trans H.move.act.w_le_J) H.square) H.deviation

theorem gap_test : value a.gapTest.lo ≤ t.J - t.w := by
  have h := ((((H.sw.core.J.sub H.sw.core.w).sub (point_fits a.S)).sub
    (((two_box.mul H.core.p).mul missing_fit).mul (H.ne.core.K.sub H.ne.core.J))) H.gapOK).1
  exact h.trans ((sub_le_sub (sub_le_sub H.left.gapJ H.delay)
    (mul_le_mul_of_nonneg_left H.right.gapK
      (mul_nonneg (mul_nonneg (by norm_num) H.move.nom.prob.1) budget_pos.le))).trans H.move.J_gap)

theorem gap : value a.gap ≤ t.J - t.w := by
  rw [Calc.gap, value_mono.map_max, value_mono.map_max, value_zero, value_sub]
  have hw : t.w ≤ value a.s.w.hi := H.move.score.trans_le (H.core.w H.wOK).2
  exact max_le (max_le (sub_nonneg.mpr H.move.act.w_le_J) (sub_le_sub H.j0 hw)) H.gap_test

theorem j1 : value a.j1 ≤ t.J := by
  rw [Calc.j1, value_mono.map_max, value_add]
  exact max_le H.j0 ((add_le_add H.w_le H.gap).trans_eq (by ring))

omit H in
theorem j1_nonneg : 0 ≤ value a.j1 := by
  have hw : 0 ≤ value a.s.w.lo := by
    apply value_nonneg
    change 0 ≤ min (a.d.lower.w : ℤ) (a.e.lower.w : ℤ)
    exact le_min (by positivity) (by positivity)
  rw [Calc.j1, value_mono.map_max, Calc.j0, value_mono.map_max, value_mono.map_max]
  exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hw))


end State

end ProphetSeparation.Calibration.Grid
