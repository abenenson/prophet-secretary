module

public import ProphetSeparation.Sharp.Data
public import ProphetSeparation.Upper.Check
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer test of the two coordinates

At each cubic control the named offer's remaining mass is tested at
both extremes, eight and ten tenths. The ordinary part uses the exact
price index and a finite-population multiplier.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Sharp

open Upper

/-- Denominator including the finite-population correction. -/
def den : ℕ := 40 * 99999999 * 10000000000

/-- Only the scale and denominator of this grid enter the cubic checks. -/
def aux : Grid := ⟨S, 0, 0, den, .leaf 0⟩

/-- Positive-part gains on the named prize. -/
def namedSum (w y : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (x,p) :: xs => p * (w*x-y*S) + namedSum w y xs

/-- Right side for the control with named survival `k/10`. -/
def rhs (k b w y z : ℕ) :=
  10 * namedSum w y marks * 40 * 99999999 +
    grid.rhs (k*w) (k*y + 10*z) 0 * N * 10000000000 + k*A*b*S*den

/-- Simultaneous coordinates at one end of a cubic. -/
structure Point where
  y : ℕ
  z : ℕ

/-- Segment width in thirds and three new controls. -/
structure Step where
  n : ℕ
  p : Point
  q : Point
  r : Point

/-- Check one extreme of the survival interval. -/
def test (k b w : ℕ) (a : Point) (s : Step) : Bool :=
  let m := fun v : Point ↦ k*v.y + 10*v.z
  let d := s.n*b
  aux.four (3*s.n) (m a) (m s.p) (m s.q) (m s.r)
    (rhs k b w a.y a.z) (rhs k b (w+d) s.p.y s.p.z)
    (rhs k b (w+2*d) s.q.y s.q.z) (rhs k b (w+3*d) s.r.y s.r.z)

/-- Check agreement with the linear or flat part of the cutoff weight. -/
def segment (l t : ℕ) (a : Point) (s : Step) : Bool :=
  let b := if l+t < S then 1 else 0
  let w := min S (l+t)
  0 < s.n && (l+t+3*s.n ≤ S || S ≤ l+t) &&
    test 8 b w a s && test 10 b w a s

/-- Trace the entire unit interval, checking the actual terminal bound. -/
def path (l cap : ℕ) : ℕ → Point → List Step → Bool
  | t, a, [] => t == S && a.y + a.z ≤ cap
  | t, a, s :: ss => segment l t a s && path l cap (t+3*s.n) s.r ss

/-- A cutoff knot with a targeted local upper bound and both cubic paths. -/
structure Knot where
  l : ℕ
  cap : ℕ
  rows : List Step

/-- The allowance for interpolation is one quarter the square of the gap. -/
def bridge (bound l m u n : ℕ) : Bool :=
  l ≤ u && (u-l)^2 + 4*S*m ≤ 4*S*bound && (u-l)^2 + 4*S*n ≤ 4*S*bound

/-- Consecutive knots and their checks, ending at the unit cutoff. -/
def scan (bound l m : ℕ) : List Knot → Bool
  | [] => l == S
  | k :: ks => bridge bound l m k.l k.cap && path k.l k.cap 0 ⟨0,0⟩ k.rows &&
      scan bound k.l k.cap ks

end ProphetSeparation.Sharp
