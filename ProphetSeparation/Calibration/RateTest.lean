module

public import ProphetSeparation.Calibration.CornerTest

/-!
# Scalar calibration tests for a crossing rectangle

Recompute the auxiliary coefficients from the two diagonal vertices.
All lower and upper endpoints use signed integers at scale 10^12. The
eight exported rates are compared to the entries used by the polygons.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

open Box

/-- The lower speed and the global bound on the missing time. -/
def floorSpeed := point 720000000000
def missing := point 22158113379

/-- Exact length in fixed-point units. -/
def Vertex.lengthCode (v : Vertex) : Int := 7812500000 * v.z

/-- Two opposite corners determine the uniform fee coefficients. -/
structure Calc where
  d : Vertex
  e : Vertex

namespace Calc

variable (a : Calc)

def s := rectangle a.d.core a.e.core

def L := (point a.d.lengthCode).hull (point a.e.lengthCode)

def low := (a.s.p * floorSpeed).lo
def cl := a.s.c.lo

/-- Shift of the crossing length, capped by the end of the horizon. -/
def delay := a.s.p * missing * a.s.J / (1 + point a.low * a.s.J)
def S := min ((scale : Int) - a.d.lengthCode) a.delay.hi
def stop := a.e.lengthCode + a.S

/-- Survival change, and the three reciprocal bounds. -/
def r := min (a.s.p * missing).hi (a.s.c * point a.S).hi
def H : Box := 1 / (1 - point a.r)
def h : Box := 1 / (1 - a.e.core.p * a.e.time)
def f : Box := 1 / (1 - point a.r * a.h)

/-- Three lower estimates on the actual second moment. -/
def square := a.s.w * a.s.w / (a.L + point a.S)
def deviation := a.s.J - point a.S - 2 * a.s.p * missing * (a.s.K - a.s.J)
def j0 := max (max a.s.w.lo a.square.lo) a.deviation.lo

/-- A lower bound on the gap of actual second and first moments. -/
def gapTest := a.d.core.J - a.d.core.w - point a.S -
  2 * a.s.p * missing * (a.e.core.K - a.e.core.J)
def gap := max (max 0 (a.j0 - a.s.w.hi)) a.gapTest.lo
def j1 := max a.j0 (a.s.w.lo + a.gap)

/-- Deduction per unit second moment and the remaining cubic term. -/
def credit := point a.cl * a.s.M / (1 + point a.cl * a.s.J)
def u := a.credit.lo
def cubic := a.s.N - point a.u * a.s.K
def net := max 0 a.cubic.lo

/-- A low tariff at or beyond the shifted crossing. -/
def last := min 256 (up (a.stop.toNat * 256) scale)
def half := point 500000000000

def cap := 2 * point a.net * point a.low +
  point a.gap * tariffBox a.last / (1 + a.s.c * a.s.w) -
  a.H * a.H * (point a.u + point a.S * a.d.core.C * half)

/-- Positive part allowance, tested against the final signed offset. -/
def E := max 0 (a.cap / (a.H + point a.low * a.s.J)).hi
def cost := a.s.K * a.f * (point a.E + (2 + a.f) * a.h * point a.u)
def remaining := point a.cap.lo - a.s.c * point a.r * a.cost
def factor : Box := ⟨scale, a.H.hi, a.H.ok⟩
def result := a.remaining / (a.factor + point a.low * a.s.J)
def centered := 2 * point a.net / a.s.J
def offset := min a.centered.lo a.result.lo

/-- Coefficients used by the signed prefix and tail bounds. -/
def bound := (1 / a.s.w + point a.cl) / (1 + point a.cl * point a.j1)
def excess := max 0 (a.e.core.J - a.e.core.w).hi
def tail := 1 / floorSpeed + point a.excess / (a.s.w * a.s.B)
def inv := 1 / floorSpeed

def timeOK : Bool :=
  (a.s.p * floorSpeed).ok && decide (0 ≤ a.low) && a.s.c.ok && decide (0 ≤ a.cl) &&
  a.delay.ok && (a.s.p * missing).ok && (a.s.c * point a.S).ok &&
  decide (a.r < (scale : Int)) && a.h.ok && (point a.r * a.h).ok &&
  decide ((point a.r * a.h).hi < (scale : Int))

def momentsOK : Bool :=
  a.s.w.ok && a.square.ok && a.deviation.ok && a.gapTest.ok && a.credit.ok &&
    decide (0 ≤ a.u) && a.cubic.ok

def linearOK : Bool :=
  a.cap.ok && a.result.ok && a.centered.ok && decide (max a.offset 0 ≤ a.E)

def ratesOK (v : Rates) : Bool :=
  a.bound.ok && decide (a.bound.hi ≤ (v.bound : Int)) &&
  (a.s.p * point a.offset).ok && decide ((v.plus : Int) - v.minus ≤ (a.s.p * point a.offset).lo) &&
  (2 * a.s.p * point a.u).ok && decide ((v.deduction : Int) ≤ (2 * a.s.p * point a.u).lo) &&
  (2 * a.s.p).ok && decide ((2 * a.s.p).hi ≤ (v.twice : Int)) &&
  (a.e.core.J - a.e.core.w).ok && a.tail.ok && decide (a.tail.hi ≤ (v.tail : Int)) &&
  inv.ok && decide (inv.hi ≤ (v.inv : Int)) && decide (a.stop ≤ (v.stop : Int))

def check (v : Rates) := a.timeOK && a.momentsOK && a.linearOK && a.ratesOK v

end Calc

end ProphetSeparation.Calibration.Grid
