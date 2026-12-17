module

public import ProphetSeparation.Calibration.Column

/-!
# Midpoint and trapezoid tests at crossing vertices

The primitive arrays have 257 entries, including all panel midpoints.
Sums are unrounded until division by 128 or 256. Four prefix witnesses
per vertex make the fee calculation independent of earlier columns.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

/-- Outward enclosures of primitives of the nominal speed and weighted tariff. -/
structure Primitives where
  tLo : Nat
  tHi : Nat
  fLo : Nat
  fHi : Nat

/-- Sampled powers of reciprocal survival and weighted powers. -/
structure Moments where
  w : Nat
  j : Nat
  k : Nat
  m : Nat
  n : Nat
  k4 : Nat
  n4 : Nat

/-- Upper sample at an endpoint or lower sample at a midpoint. -/
def sample (high : Bool) (p T F : Nat) : Moments :=
  let divide := if high then up else Nat.div
  let h := divide (scale * scale * scale) (scale * scale - p * T)
  let j := divide (h * h) scale
  let k := divide (h * j) scale
  let a := divide (h * k) scale
  ⟨h, j, k, divide (j * F) scale, divide (k * F) scale, a, divide (a * F) scale⟩

/-- Upper sample at panel boundary `i`, given rightmost boundary `z`. -/
def Primitives.hi (t : Primitives) (z p i : Nat) : Moments :=
  sample true p (digit 48 t.tHi (2*z) - digit 48 t.tLo (2*i))
    (digit 48 t.fHi (2*z) - digit 48 t.fLo (2*i))

/-- Lower sample on panel `i`. -/
def Primitives.lo (t : Primitives) (z p i : Nat) : Moments :=
  sample false p (digit 48 t.tLo (2*z) - digit 48 t.tHi (2*i+1))
    (digit 48 t.fLo (2*z) - digit 48 t.fHi (2*i+1))

/-- Sum over panels strictly to the left of the given boundary. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => f i + total f i

/-- Check every panel in a prefix. -/
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => f i && every f i

/-- A nominal crossing vertex indexed by its length in panels and scaled prior mass. -/
structure Vertex where
  z : Nat
  p : Nat
  lower : Moments
  upper : Moments
  sums : Prefix

/-- Check an enclosure using a midpoint lower and trapezoid upper. -/
def Vertex.encloses (a : Vertex) (t : Primitives) (f : Moments → Nat) : Bool :=
  let hi := fun i ↦ f (t.hi a.z a.p i)
  let lo := fun i ↦ f (t.lo a.z a.p i)
  decide (f a.lower * 128 ≤ total lo a.z) &&
    decide (total (fun i ↦ hi i + hi (i+1)) a.z ≤ f a.upper * 256)

/-- Check increments of all four running sums. -/
def Vertex.panel (a : Vertex) (t : Primitives) (i : Nat) : Bool :=
  let h := t.hi a.z a.p i
  let r := t.hi a.z a.p (i + 1)
  let l := t.lo a.z a.p i
  let test := fun d x ↦ decide (digit 64 d (i + 1) = digit 64 d i + x)
  test a.sums.jHigh (h.j + r.j) && test a.sums.nHigh (h.n + r.n) &&
    test a.sums.jLow l.j && test a.sums.kLow l.k

/-- All seven integral enclosures, including the prefixes used in pricing. -/
def Vertex.valid (a : Vertex) (t : Primitives) : Bool :=
  decide (a.p * digit 48 t.tHi (2 * a.z) < scale * scale) &&
    decide (digit 64 a.sums.jHigh 0 + digit 64 a.sums.nHigh 0 +
      digit 64 a.sums.jLow 0 + digit 64 a.sums.kLow 0 = 0) &&
    every (a.panel t) a.z &&
    a.encloses t Moments.w && a.encloses t Moments.j && a.encloses t Moments.k &&
    a.encloses t Moments.m && a.encloses t Moments.n && a.encloses t Moments.k4 &&
    a.encloses t Moments.n4

end ProphetSeparation.Calibration.Grid
