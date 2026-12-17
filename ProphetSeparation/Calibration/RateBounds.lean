module

public import ProphetSeparation.Calibration.Allowance
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform rates for a deficit column

The multiplying constants in the prefix fee can now be read as
scaled natural numbers. The signed offset uses two naturals. The
tail coefficient is needed only to the right of the first crossing.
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

theorem signed : val v.plus - val v.minus ≤ s.p * value a.offset := by
  have h := (value_mono H.neg_le).trans
    (H.core.p.mul (point_fits a.offset) H.negOK).1
  rwa [value_sub, value_nat, value_nat] at h

theorem discount : val v.deduction ≤ 2 * s.p * value a.u := by
  have h := (value_mono H.sub_le).trans
    ((two_box.mul H.core.p).mul (point_fits a.u) H.subOK).1
  rwa [value_nat] at h

theorem twice : 2 * s.p ≤ val v.twice :=
  (two_box.mul H.core.p H.twiceOK).2.trans ((value_mono H.twice_le).trans_eq (value_nat _))

theorem inverse : 1 / (720 / 1000) ≤ val v.inv :=
  (one_box.div speed_fit H.invOK).2.trans ((value_mono H.inv_le).trans_eq (value_nat _))

theorem excess : s.J - s.w ≤ value a.excess :=
  (H.right.gapJ.trans (H.ne.core.J.sub H.ne.core.w H.excessOK).2).trans
    (value_mono (le_max_right _ _))

theorem tail : 1 / (720 / 1000) + (s.J - s.w) / (s.w * (1 + s.c * s.J)) ≤ val v.tail := by
  have hh := ((one_box.div speed_fit).add
    ((point_fits a.excess).div (H.core.w.mul H.core.B)) H.tailOK).2
  have h₁ := H.move.nom.w_pos
  have h₂ := H.move.nom.c_nonneg
  have h₃ := H.move.nom.J_pos
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right H.excess (by positivity))).trans
    (hh.trans ((value_mono H.tail_le).trans_eq (value_nat _)))

theorem actual_end : t.L ≤ val v.stop :=
  H.stop.trans ((value_mono H.stop_le).trans_eq (value_nat _))

theorem active {i : ℕ} {z : ℝ} (hz : z ∈ band i) (hlt : z < t.L) :
    i * scale ≤ v.stop * 128 := by
  have ht := (hz.1.trans hlt).le.trans H.actual_end
  change mark i ≤ val v.stop at ht
  unfold mark val at ht
  rw [div_le_div_iff₀ (by norm_num) scale_pos] at ht
  exact_mod_cast ht

end State

end ProphetSeparation.Calibration.Grid
