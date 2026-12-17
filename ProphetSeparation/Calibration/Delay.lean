module

public import ProphetSeparation.Calibration.Tests
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds on the extra interval

The score equation bounds the delay. At the end of the horizon
use the smaller remaining time. Both bounds on the survival change
apply throughout the rectangle.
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

theorem delay : s.eta t ≤ value a.S := by
  have hu := H.core.p.mul missing_fit
  have hj := H.core.J
  have hh := ((hu.mul hj).div (one_box.add ((point_fits a.low).mul hj)) H.delayOK).2
  rw [Calc.S, value_mono.map_min, value_sub, value_scale, Vertex.length_value]
  refine le_min ?_ ((H.move.eta_bound (value_nonneg H.low_nn) H.low).trans hh)
  exact sub_le_sub H.move.act.time.2 H.left.time

theorem stop : t.L ≤ value a.stop := by
  rw [Calc.stop, value_add, Vertex.length_value]
  exact (sub_le_iff_le_add'.mp H.delay).trans (add_le_add H.right.time le_rfl)

theorem last : t.L ≤ loc a.last := by
  have hu := value_mono (show a.stop ≤ (a.stop.toNat : ℤ) by omega)
  rw [value_nat] at hu
  have h := up_div (a.stop.toNat * 256) (show 0 < scale by decide)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_right_comm] at h
  rw [Calc.last, loc_mono.map_min]
  refine le_min ?_ ((H.stop.trans hu).trans ?_)
  · simpa [loc] using H.move.act.time.2
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr h

theorem change_le : s.rho t ≤ value a.r := by
  have hc := mul_le_mul_of_nonneg_left H.delay H.move.nom.c_nonneg
  rw [Calc.r, value_mono.map_min]
  exact le_min (H.move.rho_budget.trans (H.core.p.mul missing_fit H.massOK).2)
    ((H.move.rho_le.trans hc).trans (H.core.c.mul (point_fits a.S) H.rhoOK).2)

theorem change_lt : value a.r < 1 := value_lt_one H.r_lt

theorem endpoint : a.h.Fits (a.e.arc.h 0) := by
  rw [h_eq, lag, Drift.T_zero, sub_zero, ← one_div]
  exact one_box.div (one_box.sub (H.ne.core.p.mul H.ne.time_fit))

theorem product_lt_one : value a.r * a.e.arc.h 0 < 1 :=
  ((point_fits a.r).mul H.endpoint H.productOK).2.trans_lt (value_lt_one H.product_lt)

omit H in
theorem high_fit : a.H.Fits (1 / (1 - value a.r)) :=
  one_box.div (one_box.sub (point_fits a.r))

theorem fac_fit : a.f.Fits (1 / (1 - value a.r * a.e.arc.h 0)) :=
  one_box.div (one_box.sub ((point_fits a.r).mul H.endpoint))

theorem high_ge : 1 ≤ 1 / (1 - value a.r) := by
  rw [le_div_iff₀ (sub_pos.mpr H.change_lt), one_mul]
  exact sub_le_self _ (H.move.rho_nonneg.trans H.change_le)


end State

end ProphetSeparation.Calibration.Grid
