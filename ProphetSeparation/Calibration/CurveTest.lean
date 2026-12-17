module

public import ProphetSeparation.Calibration.MassKnots
public import ProphetSeparation.Calibration.Knots

/-!
# Exact knot and quadrature checks

Ratios and integrals in the availability check use rational arithmetic.
The four arrays of primitive enclosures and the four arrays of function
values used by the rectangle tests are checked against the same curves.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

/-- Fixed-point enclosures at spacing 1/256. -/
structure Signals where
  uLo : Nat
  uHi : Nat
  cLo : Nat
  cHi : Nat

/-- Nominal knot speed, derived from the mass data. -/
def qU (i : Nat) : ℚ := (720 / 1000) / (1 - 720 / 1000 * (Mass.heights i / (Mass.S : ℚ)))

/-- Knot coordinate for the ratio prefix check. -/
def qTick (i : Nat) : ℚ := i / 32

/-- Running lower quadrature for the weighted prefix. -/
def qPrefix (f : Nat → ℚ) : Nat → ℚ
  | 0 => 0
  | i + 1 => qPrefix f i + (qTick (i+1) ^ 2 - qTick i ^ 2) *
      min (f i / qU i) (f (i+1) / qU (i+1))

/-- Pointwise checks at the primary knots. -/
def goodKnot (f : Nat → ℚ) (i : Nat) : Bool :=
  decide (720 / 1000 ≤ qU i) && decide (qU i ≤ 261 / 100) &&
    decide (0 ≤ f i) && decide (qTick i ^ 2 * (f i / qU i) ≤ qPrefix f i)

/-- Order on every primary panel. -/
def fallingKnot (f : Nat → ℚ) (i : Nat) : Bool :=
  decide (qU (i+1) ≤ qU i) && decide (f (i+1) ≤ f i)

/-- Piecewise linear interpolation at the half-panel knots. -/
def qSample (f : Nat → ℚ) (i : Nat) : ℚ :=
  let j := min (i / 8) 31
  f j + ((i : ℚ) / 8 - j) * (f (j+1) - f j)

/-- Exact primitive at the half-panel knots. -/
def qArea (f : Nat → ℚ) : Nat → ℚ
  | 0 => 0
  | i + 1 => qArea f i + (qSample f i + qSample f (i+1)) / 512

/-- Ratio at a half-panel knot. -/
def qW (f : Nat → ℚ) (i : Nat) := qSample f i / qSample qU i

/-- Upper quadrature of the ratio through the requested full panel. -/
def qFee (f : Nat → ℚ) : Nat → ℚ
  | 0 => 0
  | i + 1 =>
    let x := qW f (2*i)
    let y := qW f (2*(i+1))
    qFee f i + (if y ≤ x then qW f (2*i+1) else (x+y)/2) / 128

/-- Outward rounding to the common fixed-point scale. -/
def enclosesQ (lo hi i : Nat) (x : ℚ) : Bool :=
  decide ((digit 48 lo i : ℚ) / scale ≤ x) && decide (x ≤ (digit 48 hi i : ℚ) / scale)

/-- All tabulated data at one half-panel knot. -/
def node (f : Nat → ℚ) (s : Signals) (i : Nat) : Bool :=
  enclosesQ s.uLo s.uHi i (qSample qU i) &&
  enclosesQ s.cLo s.cHi i (qSample f i) &&
  enclosesQ primitives.tLo primitives.tHi i (qArea qU i) &&
  enclosesQ primitives.fLo primitives.fHi i (qArea f i)

/-- Combined availability, short-interval denominator and total missing-speed budget. -/
def balance (f : Nat → ℚ) : Bool :=
  decide (qArea qU 8 < 1) && decide (qArea qU 256 - 1 ≤ 22158113379 / 10 ^ 12) &&
    decide (532225503081 / 10 ^ 12 ≤ qArea f 256 * (1 / (720 / 1000)) - qFee f 128)

end ProphetSeparation.Calibration.Grid
