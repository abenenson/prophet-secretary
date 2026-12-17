module

public import ProphetSeparation.Calibration.CurveData
public import ProphetSeparation.Calibration.Box

/-!
# Curvature and corner tests for the calibrated mesh

Use the lower of the two diagonal corners for lower moment bounds
and the upper corner for upper bounds. Power differences recover
lag moments when the prior is positive. At zero prior only the
lower endpoint is needed, and zero is valid for every lag moment.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

open Box

def sampleBox (lo hi i : Nat) := span (digit 48 lo i) (digit 48 hi i)

def tariffBox (i : Nat) := sampleBox signals.cLo signals.cHi i

def Vertex.time (v : Vertex) := sampleBox primitives.tLo primitives.tHi (2 * v.z)

def Vertex.totalCost (v : Vertex) := sampleBox primitives.fLo primitives.fHi (2 * v.z)

def Vertex.core (v : Vertex) : Core Box :=
  let m := fun (f : Moments → Nat) ↦ span (f v.lower) (f v.upper)
  ⟨point v.p, sampleBox signals.uLo signals.uHi (2 * v.z), tariffBox (2 * v.z),
    m Moments.w, m Moments.j, m Moments.k, m Moments.m, m Moments.n, m Moments.k4, m Moments.n4⟩

def rectangle (d e : Core Box) : Core Box :=
  ⟨hull d.p e.p, hull d.U e.U, hull d.C e.C, hull d.w e.w, hull d.J e.J,
    hull d.K e.K, hull d.M e.M, hull d.N e.N, hull d.K4 e.K4, hull d.N4 e.N4⟩

def powerDiff (s : Core Box) : LagData Box :=
  let p2 := s.p * s.p
  ⟨(s.J - s.w) / s.p, (s.K - s.J) / s.p, (s.N - s.M) / s.p,
    (s.K - 2 * s.J + s.w) / p2, (s.K4 - 2 * s.K + s.J) / p2,
    (s.N4 - 2 * s.N + s.M) / p2⟩

def lagSpan (zero : Bool) (d e : Box) : Box :=
  ⟨if zero then 0 else max 0 d.lo, e.hi, (zero || d.ok) && e.ok⟩

def lagBox (d e : Core Box) : LagData Box :=
  let f := lagSpan (decide (d.p.lo = 0))
  let a := powerDiff d
  let b := powerDiff e
  ⟨f a.w b.w, f a.J b.J, f a.M b.M, f a.ww b.ww, f a.JJ b.JJ, f a.MM b.MM⟩

def timeSecond (d e : Core Box) : Box :=
  let s := rectangle d e
  let c1 := s.p * (e.U - d.U) * 64
  let C1 := (e.C - d.C) * 64
  s.adjustedSecond (s.alongTime c1 C1) (span 0 scale)

def priorSecond (d e : Core Box) : Box :=
  let s := rectangle d e
  s.adjustedSecond (s.alongPrior (lagBox d e)) (span 0 scale)

def penalty (x : Box) : Nat := up (-x.lo).toNat 32768

def Vertex.rank (v : Vertex) : Box := (1 - v.core.p) * v.core.w

def Vertex.charge (v : Vertex) : Box :=
  let s := v.core
  v.totalCost - s.A * s.M / s.B

def Corner.test (q : Corner) (v : Vertex) (err : Nat) : Bool :=
  v.rank.ok && v.charge.ok && decide ((q.rank : Int) ≤ v.rank.lo) &&
    decide (v.charge.hi + err ≤ (q.charge : Int))

def Cell.corners (a : Cell) (d e b c : Vertex) : Bool :=
  let t := timeSecond d.core e.core
  let p := priorSecond d.core e.core
  let err := penalty t + penalty p
  t.ok && p.ok && a.sw.test d err && a.ne.test e err && a.nw.test b err && a.se.test c err

end ProphetSeparation.Calibration.Grid
