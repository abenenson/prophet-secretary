module

public import ProphetSeparation.Calibration.ShapeTest

/-!
# Exact quadratic tests for the increment bound

The log parameter is divided into 9225 intervals of width 1/8192.
The polynomial is the degree-14 Taylor approximation to (exp k - 1) / k,
with common denominator 8 · 15! · 8192^15. Adding i^15 to the numerator
pays twice the next Taylor term.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Quadratic

/-- Common denominator of the Taylor bounds. -/
def denominator : Nat :=
  525337922860382784221870284145546861659614251465655387544413737582592000

/-- Taylor lower bound numerator at the left endpoint. -/
def numerator (i : Nat) : Nat :=
  525337922860382784221870284145546861659614251465655387544413737582592000 +
  i * (32064082205833910169791887460055350443091690152933068087427596288000 +
  i * (1304690844963944912507807920737929298628405361040570804338688000 +
  i * (39816004790159451675653317893613565021618815949724450816000 +
  i * (972070429447252238175129831387049927285615623772569600 +
  i * (19776823515772547163393754707581582179476229324800 +
  i * (344880432403957644450923456814689979413299200 +
  i * (5262457769835779486861014660868682547200 +
  i * (71376651609100741738023744857702400 +
  i * (871297016712655538794235166720 +
  i * (9669045373675598575042560 +
  i * (98358615861771632640 +
  i * (923589767331840 +
  i * (8053063680 +
  i * (65536))))))))))))))

/-- Upper bound on the speed. -/
def limit : ℚ := 261 / 100

/-- Lower bound on the first moment of normalized survival. -/
def floorL : ℚ := 61 / 100

/-- Test the endpoint signs or use a nonpositive discriminant. -/
def test (i : Nat) : Bool :=
  let a : ℚ := numerator i / denominator
  let b : ℚ := (numerator (i + 1) + (i + 1) ^ 15 : Nat) / denominator
  let k : ℚ := i / 8192
  let r := a * (1 + k * a / 2)
  let M := (b ^ 3 / 2 - (r - b ^ 2) / limit) / r
  let c₀ := a - M
  let c₁ := 2 * a ^ 2 - M * (1 + 2 * r + b * (b - 1) / floorL)
  let c₂ := a ^ 3 - M * (2 * r - a * (a - 1) / (floorL * limit))
  decide (0 ≤ M) && decide (0 ≤ 2 * r - a * (a - 1) / (floorL * limit)) &&
    decide (0 ≤ c₀) && ((decide (0 ≤ c₁) && decide (0 ≤ c₁ + limit * c₂)) ||
    (decide (0 < c₂) && decide (c₁ ^ 2 ≤ 4 * c₀ * c₂)))

/-- A batch of consecutive tests. -/
def batch (start count : Nat) : Bool := Grid.every (fun i ↦ test (start + i)) count

end ProphetSeparation.Calibration.Quadratic
