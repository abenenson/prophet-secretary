module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Depletion sign criterion

The three rows are functions of the remaining horizon at the sure date.
`Sign` states the implication between their weighted integrals.
-/

@[expose] public section
noncomputable section
namespace ProphetSeparation.SignCert

open Real

/-- Survival over an eligible interval. -/
protected def E (P x : ℝ) := exp (-(P * x))

/-- Truncated exponential moment. -/
protected def M (P : ℝ) (k : ℕ) (x : ℝ) := ∫ y in (0 : ℝ)..x, y ^ k * SignCert.E P y

/-- Zeroth moment. -/
protected def F (P : ℝ) := SignCert.M P 0

/-- Unit interval moment. -/
def phi (k : ℕ) (t : ℝ) := SignCert.M t k 1

/-- Continuous extension at zero of the logarithmic quotient. -/
protected def L (t : ℝ) := if t = 0 then 1 else -log (1 - t) / t

/-- Offset in the bottom price. -/
protected def z (P A B : ℝ) :=
  let w := min A B
  w ^ 2 / B * (phi 0 (P * w) - phi 1 (P * w))

/-- Bottom price. -/
protected def v (P A B : ℝ) := SignCert.F P (max A B) + SignCert.E P (max A B) * SignCert.z P A B

/-- Crossing horizon capped at one. -/
protected def D (P A B : ℝ) :=
  let u := max A B
  u + min (1 - u) (SignCert.z P A B * SignCert.L (P * SignCert.z P A B))

/-- Eligible length conditional on the sure date. -/
protected def len (P A B x : ℝ) :=
  if x ≤ A then max (B - x) 0 else min (SignCert.D P A B) (max x B)

/-- Sure payoff upon acceptance. -/
protected def b₀ (P A x : ℝ) := if x ≤ A then SignCert.F P A else 0

/-- Continuation coefficient. -/
protected def q (P A x : ℝ) := if x ≤ A then SignCert.E P A else 1

/-- First stationary row. -/
def c₁ (P A B x : ℝ) :=
  let l := SignCert.len P A B x
  (if x ≤ A then SignCert.E P l else 0) - SignCert.M P 0 l

/-- Second stationary row. -/
def c₂ (P A B x : ℝ) :=
  let l := SignCert.len P A B x
  (SignCert.F P A - SignCert.b₀ P A x) * SignCert.M P 0 l - SignCert.q P A x * SignCert.M P 1 l

/-- Depletion row. -/
def jRow (P A B x : ℝ) :=
  let l := SignCert.len P A B x
  (SignCert.v P A B - SignCert.b₀ P A x) * (SignCert.M P 1 l - SignCert.M P 0 l / 2) +
    SignCert.q P A x * (SignCert.M P 1 l - SignCert.M P 2 l) / 2

/-- The parameter domain and the two necessary price inequalities. -/
structure Domain (P A B : ℝ) : Prop where
  mass : P ∈ Set.Ioc (0 : ℝ) (7 / 2)
  sure : A ∈ Set.Ioc (0 : ℝ) (724 / 1000)
  stream : B ∈ Set.Ioc (0 : ℝ) 1
  upper : 1000 * SignCert.F P A ≤ 724 * SignCert.E P A
  lower : 38 * SignCert.F P 1 ≤ 1000 * SignCert.F P A * SignCert.E P 1

/-- Admissible weights, with no monotonicity or smoothness requirement. -/
structure Weight (P A B : ℝ) (W : ℝ → ℝ) : Prop where
  measurable : AEMeasurable W (MeasureTheory.volume.restrict (Set.Ioc 0 1))
  initial : ∀ x ∈ Set.Icc 0 B, W x = 1
  middle : ∀ x ∈ Set.Ioc B (SignCert.D P A B), W x ∈ Set.Icc 1 (exp (P * (x - B)))
  tail : ∀ x ∈ Set.Ioc (SignCert.D P A B) 1,
    W x ∈ Set.Icc (SignCert.E P (x - SignCert.D P A B)) (exp (P * (SignCert.D P A B - B)))

/-- The sign lemma after conditioning on the sure date. -/
def Sign : Prop :=
  ∀ {P A B : ℝ} {W : ℝ → ℝ}, Domain P A B → Weight P A B W →
    (∫ x in (0 : ℝ)..1, W x * c₁ P A B x) = 0 →
    (∫ x in (0 : ℝ)..1, W x * c₂ P A B x) = 0 →
    (∫ x in (0 : ℝ)..1, W x * jRow P A B x) < 0

end ProphetSeparation.SignCert
