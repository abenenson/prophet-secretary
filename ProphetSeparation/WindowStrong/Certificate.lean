module

public import Mathlib.Data.Nat.Basic

/-!
# Integer certificate for the activation clock at 903/1250

For each number of full steps, the five nodes split the partial step into four
intervals. The outer tangent on each half and the midpoint tangent are checked
on adjacent intervals. Rounding a crossing up permits using the same node for
both inequalities. The two checks at a shared node avoid any reliance on a
floating point intersection. `checked` covers all 65 knots and `time_sum`
gives the numerator of the composite trapezoid bound.
-/

@[expose] public section

namespace ProphetSeparation.WindowStrong.Certificate

/-- Units per one in the tables of partial steps and reciprocal bounds. -/
def scale : ℕ := 100000000

/-- A full step in integer units. -/
def block : ℕ := 18000000

/-- Endpoints, midpoint and the two rounded tangent crossings for each block count. -/
def nodes : ℕ → List ℕ
  | 0 => [0, 4574101, 9000000, 13576624, 18000000]
  | 1 => [0, 4625110, 9000000, 13642271, 18000000]
  | 2 => [0, 4680879, 9000000, 13712374, 18000000]
  | 3 => [0, 4756817, 9000000, 13813231, 18000000]
  | 4 => [0, 4892471, 9000000, 14021565, 18000000]
  | 5 => [0, 2711203, 5000000, 7771167, 10000000]
  | _ => []

/-- Partial step at a node, in integer units. -/
def node (k i : ℕ) := ((nodes k)[i]?).getD 0

/-- Point of tangency used on interval `i`. -/
def anchor (k i : ℕ) := node k (2 * ((i + 1) / 2))

/-- Bounds on the normalized reciprocal survival at the 65 clock knots. -/
def heights : List ℕ :=
  [260230548, 235824234, 215603376, 198576355, 184041866, 171489927, 160540797,
   151255231, 143368874, 136264143, 130515191, 125455166, 120772847, 117096145,
   113716602, 110526660, 107510802, 104655156, 102344691, 100282099, 98301002,
   96396662, 94564705, 92950188, 91581878, 90253268, 88962657, 87708436,
   86525422, 85575998, 84647184, 83738315, 82848756, 81993110, 81261350,
   80599746, 79948829, 79308341, 78678033, 78127042, 77656454, 77191502,
   76732084, 76278101, 75874217, 75504819, 75181172, 74860288, 74542131,
   74226667, 73992911, 73781682, 73571655, 73362821, 73170390, 73009732,
   72850853, 72733375, 72616274, 72499550, 72389501, 72352068, 72314674,
   72277318, 72240001]

/-- Reciprocal bound in integer units. -/
def height (j : ℕ) := (heights[j]?).getD 0

/-- Tangent at `a` represented as `(v + slope * (x - a)) / den`. -/
structure Line where
  v : ℕ
  slope : ℕ
  den : ℕ

/-- Add the tangent of one reciprocal to the partial-step tangent. -/
def tangent : ℕ → ℕ → Line
  | 0, a =>
    let r := 25 * scale - 9 * a
    ⟨25 * a * r, 625 * scale, r ^ 2⟩
  | k + 1, a =>
    let t := tangent k a
    let r := scale - a - block * k
    let e := 1169 * r ^ 2
    ⟨t.v * e + t.den * 225 * scale * r, t.slope * e + t.den * 225 * scale, t.den * e⟩

/-- Integer form of the reciprocal estimate using a single tangent at one endpoint. -/
def test (k a x j : ℕ) : Bool :=
  let t := tangent k a
  let y := height j
  let r := scale - x - block * k
  decide (903 * 64 * scale ^ 2 * t.den + 903 * j * y * scale * t.slope * a ≤
    y * ((347 * scale + 903 * r) * 64 * t.den + 903 * j * scale * (t.v + t.slope * x)))

/-- Both endpoint tests on every clock knot of one interval. -/
def interval (k i : ℕ) : Bool :=
  let l := node k i
  let u := node k (i + 1)
  let a := anchor k i
  decide (l ≤ a ∧ a ≤ u ∧ u + block * k ≤ scale) &&
    (List.range 65).all fun j ↦ test k a l j && test k a u j

/-- Check that the intervals cover the partial-step domain and check their endpoints. -/
def check : Bool :=
  (List.range 6).all fun k ↦
    decide (node k 0 = 0 ∧ node k 4 = min block (scale - block * k)) &&
      (List.range 4).all (interval k)

/-- Numerator of the time bound through the first `j` panels. -/
def budget : ℕ → ℕ
  | 0 => 0
  | j + 1 => budget j + (height j + height (j + 1))

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- All endpoint inequalities hold on the four intervals for each of six block counts. -/
theorem checked : check = true := by
  decide +kernel

/-- The numerator of the time bound over all 64 panels is `12798033195`. -/
theorem time_sum : budget 64 = 12798033195 := by
  decide +kernel

end ProphetSeparation.WindowStrong.Certificate
