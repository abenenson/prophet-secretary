module

public import ProphetSeparation.Calibration.CurveData
public import ProphetSeparation.Calibration.Polygons

/-!
# Integer checks of the price polygons

Each polygon has increasing abscissae, slopes in the unit interval
in decreasing order, and a bounded trapezoid sum. Its zero-rank
height includes the full short-crossing charge in this column.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

/-- The column at a given time index. The default lies beyond the checked range. -/
def col (i : Nat) : Column := columns.getD i column0

namespace Column

/-- Rank at a polygon vertex. -/
def X (b : Column) (i : Nat) := digit 48 b.ranks i

/-- Height at a polygon vertex. -/
def Y (b : Column) (i : Nat) := digit 48 b.heights i

/-- Width in fixed-point units. -/
def dx (b : Column) (i : Nat) := b.X (i+1) - b.X i

/-- Height increment in fixed-point units. -/
def dy (b : Column) (i : Nat) := b.Y (i+1) - b.Y i

def segment (b : Column) (i : Nat) : Bool :=
  decide (b.X i < b.X (i+1)) && decide (b.Y i ≤ b.Y (i+1)) && decide (b.dy i ≤ b.dx i)

def turn (b : Column) (i : Nat) : Bool :=
  decide (b.dy (i+1) * b.dx i ≤ b.dy i * b.dx (i+1))

def hull (b : Column) : Bool :=
  decide (0 < b.segments) && decide (b.X 0 = 0) && decide (b.X b.segments = scale) &&
    every b.segment b.segments && every b.turn (b.segments - 1) &&
    decide (total (fun i ↦ b.dx i * (b.Y i + b.Y (i+1))) b.segments ≤
      2 * scale * 532200408201)

def endpoints (b : Column) (i : Nat) : Bool :=
  let w := (b.weight : ℚ) / scale
  decide (qW qC (2*i) ≤ w) && decide (qW qC (2*(i+1)) ≤ w) &&
    decide (qC 0 * (1 / 32 / (1 - qArea qU 8)) +
      22158113379 / 10 ^ 12 * (w * (1 / (720 / 1000))) ≤ (b.Y 0 : ℚ) / scale)

end Column

def hullTest (i : Nat) : Bool := (col i).hull && (col i).endpoints i

end ProphetSeparation.Calibration.Grid
