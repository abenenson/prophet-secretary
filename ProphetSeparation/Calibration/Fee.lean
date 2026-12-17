module

public import ProphetSeparation.Calibration.Linked
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sufficient fee on all three intervals

Apply the signed estimate before the nominal crossing, the gap
bound between the crossings, and the base charge after the actual
crossing. On straddling columns the maximum pays either charge.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Slice

variable {a : Calc} {v : Rates} {s t : Slice} {b : Cell} {i W : ℕ} {z : ℝ}

namespace Linked

variable (H : Linked a b s t)
include H

theorem inside (hi : i < 128) (hz : z ∈ band i) (hl : z < s.L) :
    s.inside t costCurve ratio (value a.u) (value a.offset) z ≤ val (b.fee i (col i).weight) := by
  have hw := (sub_le_sub H.inverse val_scale.le).trans (sub_upper le_rfl le_rfl)
  have h₁ := mul_le_mul (ratio_le_weight hi hz) hw (by norm_num) (val_nonneg _)
  have hr := H.raw_le hi hz hl
  have hn (x : ℕ) : 0 ≤ twiceScaled x := div_nonneg (val_nonneg _) scale_pos.le
  have h₂ := (mul_le_mul_of_nonneg_left hr
    (H.move.act.beta_pos H.move.nom.c_nonneg).le).trans
    (mul_le_mul_of_nonneg_right H.beta (hn _))
  refine le_trans ?_ (val_mono (Cell.inner_le (H.before hz hl)))
  rw [Cell.inner, val_add]
  exact add_le_add (h₁.trans (mul_up _ _)) (h₂.trans (twice_up _ _))

theorem base (hi : i < 128) (hz : z ∈ band i) (hl : t.L < z) :
    Slice.base ratio z ≤ val (b.fee i (col i).weight) := by
  refine le_trans ?_ (val_mono (Cell.outer_le (H.after hz (H.move.order.trans_lt hl))))
  have h := mul_le_mul (ratio_le_weight hi hz) H.inverse (by norm_num) (val_nonneg _)
  refine h.trans ((mul_le_mul_of_nonneg_left (val_mono ?_) (val_nonneg _)).trans (mul_up _ _))
  split
  · exact le_max_left _ _
  exact le_rfl

theorem middle (hi : i < 128) (hz : z ∈ band i) (hl : s.L < z) (hu : z < t.L) :
    s.middle ratio z ≤ val (b.fee i (col i).weight) := by
  refine le_trans ?_ (val_mono (Cell.outer_le (H.after hz hl)))
  rw [Rates.outer, ite_eq_left (H.active hz hu)]
  have h₀ := H.move.nom.w_pos
  have h₁ := H.move.nom.c_nonneg
  have h₂ := H.move.nom.J_pos
  have hn := div_nonneg (sub_nonneg.mpr H.move.nom.w_le_J)
    (show 0 ≤ s.w * (1 + s.c * s.J) by positivity)
  exact (mul_le_mul (ratio_le_weight hi hz)
    (H.tail.trans (val_mono (le_max_right _ _))) (add_nonneg (by norm_num) hn)
    (val_nonneg _)).trans (mul_up _ _)

end Linked

theorem paid {d e u w : Vertex} (H : Frame d e u w)
    (L : Pair d.arc s) (R : Pair s e.arc) (ht : Shift s t)
    (hℓ : b.link d e = true) (hc : b.corners d e u w = true)
    (ha : (Calc.mk d e).check b.rates = true) (hp : b.all 0 columns = true) :
    s.Rated t costCurve ratio prices := by
  have h := linked ⟨checked ha, H.sw, H.ne, L, R, ht⟩ hℓ
  refine ⟨_, _, h.linear, ?_⟩
  intro j hj
  exact ⟨_, val_nonneg _, H.charge L R hc hp h.delta hj, fun _ hz ↦
    ⟨h.inside hj hz, h.middle hj hz, h.base hj hz⟩⟩


end ProphetSeparation.Calibration.Grid
