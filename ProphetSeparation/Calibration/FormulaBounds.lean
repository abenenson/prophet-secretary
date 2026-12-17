module

public import ProphetSeparation.Calibration.BoxSound
public import ProphetSeparation.Calibration.CornerTest
public import ProphetSeparation.Calibration.Patch
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivative formulas preserve interval bounds

A single proof handles both directions once the corresponding
moment and derivative inputs have been enclosed.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Box

/-- A componentwise enclosure for the inputs to the derivative formulas. -/
structure Bounds (b : Core Box) (s : Core ℝ) : Prop where
  p : b.p.Fits s.p
  U : b.U.Fits s.U
  C : b.C.Fits s.C
  w : b.w.Fits s.w
  J : b.J.Fits s.J
  K : b.K.Fits s.K
  M : b.M.Fits s.M
  N : b.N.Fits s.N
  K4 : b.K4.Fits s.K4
  N4 : b.N4.Fits s.N4

/-- The six lag moments are bounded simultaneously. -/
structure LagBounds (b : LagData Box) (s : LagData ℝ) : Prop where
  w : b.w.Fits s.w
  J : b.J.Fits s.J
  M : b.M.Fits s.M
  ww : b.ww.Fits s.ww
  JJ : b.JJ.Fits s.JJ
  MM : b.MM.Fits s.MM

/-- Pure derivatives bounded in the same direction. -/
structure DerivBounds (b : Calibration.Rates Box) (s : Calibration.Rates ℝ) : Prop where
  c1 : b.c1.Fits s.c1
  w1 : b.w1.Fits s.w1
  w2 : b.w2.Fits s.w2
  J1 : b.J1.Fits s.J1
  J2 : b.J2.Fits s.J2
  M1 : b.M1.Fits s.M1
  M2 : b.M2.Fits s.M2
  F2 : b.F2.Fits s.F2
  R2 : b.R2.Fits s.R2

variable {b : Core Box} {s : Core ℝ} {d : Calibration.Rates Box} {r : Calibration.Rates ℝ}
variable {x y : Box} {u v : ℝ}

theorem zero_box : (0 : Box).Fits 0 := by simpa using num 0
theorem one_box : (1 : Box).Fits 1 := by simpa using num 1
theorem two_box : (2 : Box).Fits 2 := by simpa using num 2
theorem three_box : (3 : Box).Fits 3 := by simpa using num 3
theorem six_box : (6 : Box).Fits 6 := by simpa using num 6
theorem step_box : (64 : Box).Fits 64 := by simpa using num 64

namespace Bounds

variable (H : Bounds b s)
include H

theorem c : b.c.Fits s.c := H.p.mul H.U

theorem A : b.A.Fits s.A := (one_box.div H.w).add H.c

theorem B : b.B.Fits s.B := one_box.add (H.c.mul H.J)

theorem X : b.X.Fits s.X := H.M.div H.B

theorem Z : b.Z.Fits s.Z := (H.J.sub H.w).div (H.w.mul H.B)

theorem time (hx : x.Fits u) (hy : y.Fits v) :
    DerivBounds (b.alongTime x y) (s.alongTime u v) := by
  have j := one_box.add ((two_box.mul H.c).mul H.K)
  have w := (hx.mul H.J).add (H.c.mul j)
  have m := (H.C.mul H.J).add ((two_box.mul H.c).mul H.N)
  have j2 := ((two_box.mul hx).mul H.K).add
    ((two_box.mul H.c).mul (one_box.add ((three_box.mul H.c).mul H.K4)))
  have m2 := (((hy.mul H.J).add (H.C.mul j)).add ((two_box.mul hx).mul H.N)).add
    ((two_box.mul H.c).mul ((H.C.mul H.K).add ((three_box.mul H.c).mul H.N4)))
  exact ⟨hx, H.B, w, j, j2, m, m2, hy, (one_box.sub H.p).mul w⟩

theorem prior {l : LagData Box} {h : LagData ℝ} (L : LagBounds l h) :
    DerivBounds (b.alongPrior l) (s.alongPrior h) :=
  ⟨H.U, L.w, two_box.mul L.ww, two_box.mul L.J, six_box.mul L.JJ,
    two_box.mul L.M, six_box.mul L.MM, zero_box,
    two_box.mul (((one_box.sub H.p).mul L.ww).sub L.w)⟩

variable (D : DerivBounds d r)
include D

theorem A1 : (b.A1 d).Fits (s.A1 r) := D.c1.sub (D.w1.div (H.w.mul H.w))

theorem A2 : (b.A2 d).Fits (s.A2 r) :=
  ((((two_box.mul D.w1).mul D.w1).div H.w).sub D.w2).div (H.w.mul H.w)

theorem B1 : (b.B1 d).Fits (s.B1 r) := (D.c1.mul H.J).add (H.c.mul D.J1)

theorem B2 : (b.B2 d).Fits (s.B2 r) := ((two_box.mul D.c1).mul D.J1).add (H.c.mul D.J2)

theorem loss : (b.loss d).Fits (s.loss r) :=
  ((H.A.mul D.M1).div H.B).sub (H.X.mul (((D.c1.mul H.Z).add
    (D.w1.div (H.w.mul H.w))).add (((H.A.mul H.c).mul D.J1).div H.B)))

theorem second (hx : x.Fits u) : (b.adjustedSecond d x).Fits (s.adjustedSecond r u) := by
  have a := ((H.A.mul (H.B2 D)).mul H.X).sub ((H.A2 D).mul H.M)
  have b := (a.sub ((two_box.mul (H.A1 D)).mul D.M1)).sub (H.A.mul D.M2)
  have c := b.add ((two_box.mul (H.B1 D)).mul (H.loss D))
  exact (D.F2.add (c.div H.B)).sub (hx.mul D.R2)

end Bounds

end ProphetSeparation.Calibration.Grid
