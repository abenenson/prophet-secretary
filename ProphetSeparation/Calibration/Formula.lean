module

/-!
# Formulas for the two pure second derivatives

Use the same expressions for real differentiation and interval
evaluation. The rearrangement of the first derivative of the price
deduction uses the gap between the second and first moments.
Differentiating B times the deduction twice gives the term A₂ M,
whereas B₂ multiplies the deduction A X with X = M / B.
-/

@[expose] public section

namespace ProphetSeparation.Calibration

/-- Local speed, tariff, and moment values at a crossing. -/
structure Core (α : Type) where
  p : α
  U : α
  C : α
  w : α
  J : α
  K : α
  M : α
  N : α
  K4 : α
  N4 : α

/-- Integrals of the first and second powers of the time lag. -/
structure LagData (α : Type) where
  w : α
  J : α
  M : α
  ww : α
  JJ : α
  MM : α

/-- Derivatives along one of the two coordinate axes. -/
structure Rates (α : Type) where
  c1 : α
  w1 : α
  w2 : α
  J1 : α
  J2 : α
  M1 : α
  M2 : α
  F2 : α
  R2 : α

namespace Core

variable {α : Type} [Add α] [Sub α] [Mul α] [Div α] [OfNat α 0] [OfNat α 1]
  [OfNat α 2] [OfNat α 3] [OfNat α 6]

def c (s : Core α) := s.p * s.U

def A (s : Core α) := 1 / s.w + s.c

def B (s : Core α) := 1 + s.c * s.J

def X (s : Core α) := s.M / s.B

def Z (s : Core α) := (s.J - s.w) / (s.w * s.B)

def A1 (s : Core α) (d : Rates α) := d.c1 - d.w1 / (s.w * s.w)

def A2 (s : Core α) (d : Rates α) := (2 * d.w1 * d.w1 / s.w - d.w2) / (s.w * s.w)

def B1 (s : Core α) (d : Rates α) := d.c1 * s.J + s.c * d.J1

def B2 (s : Core α) (d : Rates α) := 2 * d.c1 * d.J1 + s.c * d.J2

/-- First derivative of the deduction from the tariff primitive. -/
def loss (s : Core α) (d : Rates α) :=
  s.A * d.M1 / s.B - s.X *
    (d.c1 * s.Z + d.w1 / (s.w * s.w) + s.A * s.c * d.J1 / s.B)

/-- Second derivative of the charge less the slope times rank. -/
def adjustedSecond (s : Core α) (d : Rates α) (σ : α) :=
  d.F2 + (s.A * s.B2 d * s.X - s.A2 d * s.M - 2 * s.A1 d * d.M1 -
    s.A * d.M2 + 2 * s.B1 d * s.loss d) / s.B - σ * d.R2

/-- Derivatives at fixed prior probability. -/
def alongTime (s : Core α) (c1 C1 : α) : Rates α :=
  let J1 := 1 + 2 * s.c * s.K
  let M1 := s.C * s.J + 2 * s.c * s.N
  let w2 := c1 * s.J + s.c * J1
  let J2 := 2 * c1 * s.K + 2 * s.c * (1 + 3 * s.c * s.K4)
  let M2 := C1 * s.J + s.C * J1 + 2 * c1 * s.N + 2 * s.c * (s.C * s.K + 3 * s.c * s.N4)
  ⟨c1, s.B, w2, J1, J2, M1, M2, C1, (1 - s.p) * w2⟩

/-- Derivatives at fixed crossing time. -/
def alongPrior (s : Core α) (h : LagData α) : Rates α :=
  ⟨s.U, h.w, 2 * h.ww, 2 * h.J, 6 * h.JJ, 2 * h.M, 6 * h.MM, 0,
    2 * ((1 - s.p) * h.ww - h.w)⟩

end Core

end ProphetSeparation.Calibration
