module

public import ProphetSeparation.Calibration.OffsetBounds
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The signed centering allowance

The tariff over the extra interval is bounded at opposite endpoints.
The divisor of the centering constant depends on its sign, so we
bound the full closed interval between its two possible values.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Box Slice

/-- Upper bound on reciprocal survival on the extra interval. -/
abbrev Calc.R (a : Calc) : ℝ := 1 / (1 - value a.r)

/-- Growth factor for reciprocal survival on the common interval. -/
abbrev Calc.F (a : Calc) : ℝ := 1 / (1 - value a.r * a.e.arc.h 0)

/-- The coefficient multiplying the signed centering constant. -/
def Calc.multiplier (a : Calc) : ℝ := if 0 ≤ value a.offset then a.R else 1

/-- Cubic allowance on the common interval. -/
abbrev Calc.loss (a : Calc) (s : Slice) :=
  s.c * value a.r * (s.K * allowance a.F (a.e.arc.h 0) (value a.u) (value a.E))

variable {a : Calc} {v : Rates} {s t : Slice}

namespace State

variable (H : State a v s t)
include H

theorem cap : value a.cap.lo ≤
    2 * value a.low * (s.N costCurve - value a.u * s.K) + s.credit t * costCurve (loc a.last) -
    a.R ^ 2 * (value a.u + value a.S * costCurve a.d.arc.L / 2) := by
  have h₀ := ((two_box.mul (point_fits a.net)).mul (point_fits a.low))
  have ht := tariff_fits (i := a.last) (min_le_left _ _)
  have h₁ := ((point_fits a.gap).mul ht).div (one_box.add (H.core.c.mul H.core.w))
  have h₂ := (point_fits a.u).add (((point_fits a.S).mul H.sw.core.C).mul half_fit)
  have hR : a.H.Fits a.R := high_fit
  have h := ((h₀.add h₁).sub ((hR.mul hR).mul h₂) H.capOK).1
  have hu : 0 ≤ 1 + s.c * s.w :=
    add_nonneg zero_le_one (mul_nonneg H.move.nom.c_nonneg H.move.nom.w_pos.le)
  have hn := mul_le_mul_of_nonneg_left H.net (mul_nonneg
    (by norm_num : (0 : ℝ) ≤ 2) (value_nonneg H.low_nn))
  have hg := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right H.gap (cost_nonneg (loc a.last))) hu
  rw [credit, H.move.score, div_mul_eq_mul_div]
  rw [H.move.score] at hg
  change value a.cap.lo ≤ 2 * value a.net * value a.low +
    value a.gap * costCurve (loc a.last) / (1 + s.c * s.w) -
    a.R * a.R * (value a.u + value a.S * costCurve a.d.arc.L * (1 / 2)) at h
  linarith only [hn, hg, h]

theorem remaining : a.remaining.Fits (value a.cap.lo - a.loss s) := by
  have he := (point_fits a.E).add (((two_box.add H.fac_fit).mul H.endpoint).mul (point_fits a.u))
  have hc := (H.core.K.mul H.fac_fit).mul he
  rw [Calc.loss, allowance, ← mul_assoc s.K]
  exact (point_fits a.cap.lo).sub ((H.core.c.mul (point_fits a.r)).mul hc)

theorem multiplier : a.multiplier ∈ Icc (1 : ℝ) a.R := by
  unfold Calc.multiplier
  split
  · exact ⟨H.high_ge, le_rfl⟩
  exact ⟨le_rfl, H.high_ge⟩

theorem factor_fit : a.factor.Fits a.multiplier := by
  intro h
  change a.multiplier ∈ Icc (value scale) (value a.H.hi)
  rw [value_scale]
  exact ⟨H.multiplier.1, H.multiplier.2.trans (high_fit h).2⟩

theorem centered :
    value a.offset + value a.low * s.J * value a.offset + (a.R - 1) * max (value a.offset) 0 +
      a.loss s ≤ value a.cap.lo := by
  have h : 0 < a.multiplier + value a.low * s.J :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le H.multiplier.1)
      (mul_nonneg (value_nonneg H.low_nn) H.move.nom.J_pos.le)
  have he : value a.offset ≤ value a.result.lo := value_mono (min_le_right _ _)
  have hr := (H.remaining.div
    (H.factor_fit.add ((point_fits a.low).mul H.core.J)) H.resultOK).1
  have hi := (le_div_iff₀ h).mp (he.trans hr)
  unfold Calc.multiplier at hi
  split at hi
  · rw [max_eq_left (by assumption)]
    linarith only [hi]
  rw [max_eq_right (le_of_not_ge (by assumption))]
  linarith only [hi]

theorem linear :
    t.price costCurve s.c ≤ s.Q costCurve +
      t.beta s.c * s.linear t costCurve (value a.u) (value a.offset) := by
  have hE := value_mono H.E_ge
  rw [value_mono.map_max, value_zero] at hE
  exact H.move.linear_bound H.offsets H.change_le H.change_lt (le_refl a.R)
    (H.right.point H.move.nom.time.1.le) H.product_lt_one (le_refl a.F) hE H.low H.delay
    (fun _ hz ↦ cost_anti (hz.2.trans H.last))
    (fun _ hz ↦ cost_anti (H.left.time.trans hz.1)) (H.centered.trans H.cap)


end State

end ProphetSeparation.Calibration.Grid
