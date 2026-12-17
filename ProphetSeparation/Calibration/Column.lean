module

/-!
# Integer checks for the one-stage pricing polygons

The grid has 64 crossing intervals, 64 prior mass intervals and 128 deficit
columns. All fixed-point quantities use scale 10^12. A column stores its
weight bound and two packed arrays for its concave polygon. Each cell
supplies a segment index for each of its four corners in every column.
The index is only a hint. Both bracketing inequalities are checked.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

/-- Fixed-point denominator for the price calculations. -/
def scale : Nat := 1000000000000

/-- Read a digit with the low index at the least significant end. -/
def digit (bits data i : Nat) : Nat := (data >>> (i * bits)) % (1 <<< bits)

/-- Concatenate blocks starting with the low indices. -/
def pack (bits : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + (pack bits xs <<< bits)

/-- An upward rounded quotient. -/
def up (x d : Nat) : Nat := (x + (d - 1)) / d

/-- Prefix estimates at the two diagonal corners of a cell. -/
structure Prefix where
  jHigh : Nat
  nHigh : Nat
  jLow : Nat
  kLow : Nat

/-- Bounds on the signed coefficients of the charge, with the coefficient
of the first prefix subtracted as a difference of two naturals. -/
structure Rates where
  bound : Nat
  plus : Nat
  minus : Nat
  deduction : Nat
  twice : Nat
  tail : Nat
  inv : Nat
  stop : Nat

/-- One column, including its polygon with the terminal vertex. -/
structure Column where
  weight : Nat
  segments : Nat
  ranks : Nat
  heights : Nat

/-- A lower rank and upper charge, the latter including the curvature allowance. -/
structure Corner where
  rank : Nat
  charge : Nat
  hints : Nat

/-- A rectangle and the data needed to check all its deficit columns. -/
structure Cell where
  start : Nat
  finish : Nat
  delta : Nat
  rates : Rates
  sums : Prefix
  sw : Corner
  ne : Corner
  nw : Corner
  se : Corner

/-- Upper fee, taking both bounds on straddling columns. Prefix digits
hold unrounded trapezoid and midpoint sums. -/
def Cell.fee (a : Cell) (j W : Nat) : Nat :=
  let r := a.rates
  let outside := up (W * (if j * scale ≤ r.stop * 128 then max r.inv r.tail else r.inv)) scale
  if j < a.finish then
    let y := min (j + 1) a.finish
    let x := min j a.start
    let high := up (digit 64 a.sums.jHigh y) 256
    let low := digit 64 a.sums.jLow x / 128
    let pos := W + r.minus
    let v := if r.plus ≤ pos then high else low
    let raw := pos * v + r.twice * up (digit 64 a.sums.nHigh y) 256 -
      (r.plus * v + r.deduction * (digit 64 a.sums.kLow x / 128))
    let inside := up (W * (r.inv - scale)) scale + up (r.bound * raw) (scale * scale)
    if j + 1 ≤ a.start then inside else max outside inside
  else outside

/-- Check the indicated segment at the clipped rank by cross multiplication. -/
def Column.covers (b : Column) (j cost : Nat) (q : Corner) : Bool :=
  let i := digit 8 q.hints j
  let x := digit 48 b.ranks i
  let u := digit 48 b.ranks (i + 1)
  let y := digit 48 b.heights i
  let v := digit 48 b.heights (i + 1)
  decide (i < b.segments) && decide (x ≤ q.rank) && decide (q.rank ≤ u) &&
    decide ((q.charge + cost) * (u - x) ≤ y * (u - q.rank) + v * (q.rank - x))

/-- All four corners use the same fee. -/
def Cell.check (a : Cell) (j : Nat) (b : Column) : Bool :=
  let cost := up (a.delta * a.fee j b.weight) scale
  b.covers j cost a.sw && b.covers j cost a.ne &&
    b.covers j cost a.nw && b.covers j cost a.se

/-- Visit every column in order. -/
def Cell.all (a : Cell) : Nat → List Column → Bool
  | _, [] => true
  | j, b :: bs => a.check j b && a.all (j + 1) bs

end ProphetSeparation.Calibration.Grid
