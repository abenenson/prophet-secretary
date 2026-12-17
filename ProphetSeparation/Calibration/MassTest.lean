module

public import ProphetSeparation.Calibration.Column
public import Mathlib.Data.Rat.Defs

/-!
# Integer tests for the 128-bin mass rows

The proposal for each bin consists of a rational tangent, a future
fraction, cleared polynomial coefficients and a vector of lower inverse
witnesses. The root-finding procedure need not be verified. Each proposed
root is substituted in the curve, and both associated lengths are tested.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Mass

open Grid

/-- Denominator for the inverse witnesses and the DP potential. -/
def S : Nat := 1000000000

/-- A trial residual and tilt at knot index n, plus the integer DP potential. -/
structure Context where
  n : Nat
  trial : Nat
  tilt : Nat
  potential : Nat

/-- Coefficients with common denominator Z. The signed quadratic term
is stored as A minus negA. -/
structure Token where
  index : Nat
  num : Nat
  den : Nat
  fraction : Nat
  A : Nat
  negA : Nat
  B : Nat
  C : Nat
  D : Nat
  L : Nat
  J : Nat
  V : Nat
  Z : Nat
  E : Nat
  Y : Nat
  roots : Nat

/-- Unscaled integer value of the potential. -/
def Context.value (t : Context) (i : Nat) : Nat := digit 48 t.potential i

/-- Check the curve at a lower inverse witness. -/
def Token.inverse (a : Token) (n i x : Nat) : Bool :=
  let d := min (i + 1) 128
  let z := 4 * n
  if x ≤ S then
    decide (d * (a.A * x * x + a.B * S * x + a.C * S * S) + z * a.L * x * S ≤
      z * a.D * S * S + d * a.negA * x * x)
  else
    decide (d * (a.J * S + a.V * (x - S)) ≤ z * a.Z * S)

/-- Potential increment check in units of 10⁻¹⁸. -/
def Token.step (a : Token) (t : Context) (i x k : Nat) : Bool :=
  decide (t.value (i-k) * S + k * a.E * S ≤ t.value i * S + k * a.Y * x)

/-- The same witness is used at lengths k and k+1 when they occur. -/
def Token.edge (a : Token) (t : Context) (i : Nat) : Bool :=
  let x := digit 40 a.roots (i - a.index)
  a.inverse t.n i x && a.step t i x a.index &&
    (if a.index < i then a.step t i x (a.index + 1) else true)

/-- Check every starting index back to the bin index, inclusive. -/
def Token.edges (a : Token) (t : Context) : Nat → Bool
  | 0 => true
  | j + 1 => a.edge t (a.index + j) && a.edges t j

/-- Exact coefficient identities, checked only once per bin. -/
def Token.shape (a : Token) (h : Context) : Bool :=
  let z : ℚ := h.n / 32
  let g : ℚ := 720 / 1000
  let v : ℚ := a.index / 128
  let u : ℚ := h.trial / S
  let q : ℚ := h.tilt / 1000
  let t : ℚ := a.num / a.den
  let f : ℚ := a.fraction / 1000
  let k := g * v
  let U := max (1 - z / (1 - k / 2)) 0
  let e := max (u - ((a.index : ℚ) + 1) / 128 * U) 0
  let R := 1 - g * u - g * z * e / (3 * (1 - z))
  let b := 1 - k * t
  let c := k * t ^ 2 * R / 2
  let r := 1 - g * f * u + g * f ^ 2 * U * (1 - u - v) / (2 * z)
  let d := k * (f + f ^ 2 * U / (2 * z))
  let Z : ℚ := a.Z
  decide (0 < Z) && decide (f ≤ 1) && decide (0 < r) && decide (k < r + d) &&
    decide (0 < b) && decide (b ≤ 1) && decide (0 ≤ c) &&
    decide ((a.A : ℚ) - a.negA = Z * ((k - d) * b)) &&
    decide ((a.B : ℚ) = Z * ((r + d - k) * b + (k - d) * c)) &&
    decide ((a.C : ℚ) = Z * ((r + d - k) * c)) &&
    decide ((a.D : ℚ) = Z * (r + d)) && decide ((a.L : ℚ) = Z * d) &&
    decide ((a.J : ℚ) = Z * (b + c)) && decide ((a.V : ℚ) = Z * (b + k * (b + c) / r)) &&
    decide ((S : ℚ) * (1 + q * c) ≤ a.E) && decide ((a.Y : ℚ) ≤ S * (1 - q * b)) &&
    decide ((a.C : ℚ) ≤ z * a.D)

/-- A single bin with all its incident DP edges. -/
def Token.valid (a : Token) (t : Context) : Bool :=
  a.shape t && a.edges t (129 - a.index)

/-- Row coverage and the backwards recurrence in fixed-point units.
The first alternative applies when the elementary cap already suffices. -/
def Context.header (t : Context) (H : Nat → Nat) (bins : List Token) : Bool :=
  decide (0 < t.n) && decide (t.n < 32) && decide (t.tilt < 1000) &&
    decide (bins.map Token.index = List.range 128) &&
    (decide (32 * S ≤ 32 * H t.n + t.n * S) ||
      (decide (t.trial ≤ H t.n) &&
        decide (1000 * t.value 128 + 128 * t.tilt * t.n * H (t.n + 1) ≤
          128 * (1000 + t.tilt * t.n) * H t.n)))

/-- The complete finite evidence needed at one interior knot. -/
def AtKnot (H : Nat → Nat) (n : Nat) : Prop :=
  ∃ t : Context, ∃ bins : List Token, t.n = n ∧ t.header H bins = true ∧
    bins.all (fun a ↦ a.valid t) = true

end ProphetSeparation.Calibration.Mass
