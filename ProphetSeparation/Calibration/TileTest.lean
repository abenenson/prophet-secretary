module

public import ProphetSeparation.Calibration.RateTest

/-!
# Coverage and wiring of the mesh

Two consecutive vertex rows supply the corners of each rectangle.
Stop early only if the score at the next lower corner exceeds one,
so all remaining prior masses in this slab are excluded.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

def Vertex.atNode (v : Vertex) (i r : Nat) : Bool :=
  decide (v.z = 2 * i) && decide (v.p = 15625000000 * r)

def Cell.link (a : Cell) (d e : Vertex) : Bool :=
  decide (a.start = d.z) && decide (a.finish = e.z) && decide (a.delta = 22158113379) &&
  decide (a.sums.jHigh = e.sums.jHigh) && decide (a.sums.nHigh = e.sums.nHigh) &&
  decide (a.sums.jLow = d.sums.jLow) && decide (a.sums.kLow = d.sums.kLow)

def Cell.tile (a : Cell) (i r : Nat) (d e b c : Vertex) : Bool :=
  decide (r < 64) && d.atNode i r && e.atNode (i+1) (r+1) &&
  b.atNode i (r+1) && c.atNode (i+1) r && a.link d e &&
  a.corners d e b c && (Calc.mk d e).check a.rates

def tiles (i : Nat) : Nat → List Cell → List Vertex → List Vertex → Bool
  | r, [], d :: _, _ => decide (r = 64) || (d.atNode i r && decide (scale < d.lower.w))
  | r, a :: as, d :: b :: ds, c :: e :: es =>
    a.tile i r d e b c && tiles i (r+1) as (b :: ds) (e :: es)
  | _, _, _, _ => false

end ProphetSeparation.Calibration.Grid
