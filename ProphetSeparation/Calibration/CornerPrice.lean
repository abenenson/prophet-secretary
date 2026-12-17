module

public import ProphetSeparation.Calibration.CellPatch
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pricing a full rectangle

Subtract the same slope at all four corners, then interpolate.
The corner charges have already reserved the cost of both chords.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Slice

variable {d e b c : Vertex} {s : Slice} {a : Cell} {i j : ℕ}

theorem corner_line {q : Corner} {x : Column} {k err fee : ℕ}
    (hv : d.Ready) (hc : q.test d err = true) (hx : x.Good)
    (hp : x.covers j fee q = true) (hk : k < x.segments) :
    d.arc.adjustedPrice (x.slope k) ≤ x.y k - x.slope k * x.x k - val fee - val err := by
  obtain ⟨hr, hq⟩ := corner_bound hv hc
  have hl := (hx.covered hp).trans ((hx.mono hr).trans (hx.le_line hk _))
  unfold adjustedPrice
  unfold Column.line at hl
  linarith only [hl, hq]

theorem Frame.charge (H : Frame d e b c) (L : Pair d.arc s) (R : Pair s e.arc)
    (hc : a.corners d e b c = true) (ha : a.all 0 columns = true)
    (hδ : a.delta = 22158113379) (hi : i < 128) :
    s.Q costCurve + budget * val (a.fee i (col i).weight) ≤ prices i s.rank := by
  have hx := hull_good hi
  have hp := Cell.check_col ha hi
  simp only [Cell.corners, Cell.check, Bool.and_eq_true] at hc hp
  obtain ⟨⟨⟨⟨⟨ht, hu⟩, sw⟩, ne⟩, nw⟩, se⟩ := hc
  obtain ⟨⟨⟨xw, xe⟩, yw⟩, ye⟩ := hp
  have hf := mul_up a.delta (a.fee i (col i).weight)
  rw [show val a.delta = budget by rw [hδ]; norm_num [val, budget, scale]] at hf
  apply hx.le_price
  intro k hk
  have hb := corner_line H.nw nw hx yw hk
  have hq := corner_line H.se se hx ye hk
  rw [H.top] at hb
  rw [H.bottom] at hq
  have hj := (H.patch ht hu).interpolate ⟨L.prob, R.prob⟩ ⟨L.time, R.time⟩ (hx.unit hk)
    (corner_line H.sw sw hx xw hk) (corner_line H.ne ne hx xe hk) hb hq
  have he : Slice.mk d.arc.D s.p s.L = s := by rw [L.drift]
  rw [he, H.step, H.dt, val_add] at hj
  unfold adjustedPrice at hj
  unfold Column.line
  linarith only [hj, hf, bend_paid (timeSecond d.core e.core), bend_paid (priorSecond d.core e.core)]

end ProphetSeparation.Calibration.Grid
