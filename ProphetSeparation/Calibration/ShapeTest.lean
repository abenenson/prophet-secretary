module

public import ProphetSeparation.Calibration.Panel
public import ProphetSeparation.Calibration.MassTest

/-!
# Integer shape iteration

A pass stores prefix sums of 512 lower bounds for normalized survival,
and suffix sums of upper drift rates. The next pass uses only the previous
prefix sums and a fixed bound for terminal survival. The last column of
prefix sums also controls the integral of reciprocal survival.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Mass (S)

/-- Extended precision for directed squaring. -/
def high : Nat := 72057594037927936

/-- Repeated squaring with a downward rounding after every multiplication. -/
def squares : Nat → Nat → Nat
  | 0, x => x
  | j + 1, x => let y := squares j x; y * y / high

/-- Lower bound for the exponential of minus the argument, in billionths. -/
def decay (x : Nat) := squares 20 (high - Grid.up (x * high) (S * 1048576)) * S / high

/-- Lower bound for the exponential of a positive argument, in billionths. -/
def growth (x : Nat) := squares 20 (high + x * high / (S * 1048576)) * S / high

/-- The first block spans the entire small-variation region. -/
def left (k : Nat) := if k = 137 then 0 else k

/-- Terminal survival lower in billionths. -/
def terminal (k : Nat) := min S (7 * growth (left k * S / 128) / 25)

/-- Fixed-scale upper speeds, rounded up at each mass knot. -/
def knot (H : Nat → Nat) (i : Nat) := Grid.up (18 * S * S) (25 * S - 18 * H i)

/-- Prefix or suffix entry in a witness. -/
def entry (a i : Nat) := Grid.digit 48 a i

/-- Increment of a prefix witness on a panel. -/
def step (a i : Nat) := entry a (i + 1) - entry a i

/-- Initial bound from the chord of the log survival. -/
def initial (k a : Nat) : Bool :=
  decide (entry a 0 = 0) && Grid.every (fun i ↦
    decide (step a i ≤ decay (Grid.up ((k + 1) * (512 - i) * S) (128 * 512)))) 512

/-- Rounded lower mass at the left of a panel, in grid units. -/
def coord (k a i : Nat) := terminal k * entry a i * 32 / (512 * S)

/-- Check the drift bound against the two enclosing knot speeds. -/
def rate (H : Nat → Nat) (k a r i : Nat) : Bool :=
  let v := coord k a i
  let j := v / S
  let y := v % S
  decide (j < 32) && decide (entry r (i + 1) * S + knot H j * (S - y) +
    knot H (j + 1) * y ≤ entry r i * S)

/-- A single pass, from prefix a to prefix b via suffix r. -/
def pass (H : Nat → Nat) (k a r b : Nat) : Bool :=
  decide (entry b 0 = 0) && Grid.every (fun i ↦ rate H k a r i &&
    decide (step b i ≤ max (step a i) (decay (Grid.up (entry r i) 512)))) 512

/-- The cumulative reciprocal bill. -/
def bill (a : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => Grid.up (S * S) (step a j) + bill a j

/-- Test both final moments at the same lower witness. -/
def finish (a : Nat) : Bool :=
  Grid.every (fun i ↦ decide (0 < step a i)) 512 &&
  decide (61 * 512 * S ≤ 100 * entry a 512) && decide (20 * bill a 512 ≤ 37 * 512 * S)

/-- A finite sequence of certified lower bounds, without a limit argument. -/
inductive Reached (H : Nat → Nat) (k : Nat) : Nat → Prop
  | start {a} : initial k a = true → Reached H k a
  | next {a r b} : Reached H k a → pass H k a r b = true → Reached H k b

/-- A block closes when a reachable witness pays both moment tests. -/
def ClosedBlock (H : Nat → Nat) (k : Nat) : Prop :=
  ∃ a, Reached H k a ∧ finish a = true

end ProphetSeparation.Calibration.Shape
