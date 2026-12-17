module

public import ProphetSeparation.Dyadic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Designated flags

The public laws are known before the designation. The table is deterministic
and may be selected separately for every instance. Positions start at zero.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Flags
open Finset MeasureTheory

/-- A fixed designation and a test of position, flags, current identity and offer. -/
structure Rule (n k : ℕ) where
  K : Finset (Fin n)
  budget : K.card ≤ k
  test : ℕ → Finset (Fin n) → Fin n → ℝ → Bool

variable {n k : ℕ}

/-- The only retained observations are the flags of previously rejected
designated labels. The number of past arrivals gives the current position. -/
def Rule.policy (r : Rule n k) : Policy n :=
  fun h ↦ r.test h.length (r.K \ remaining h)

/-- Best admissible deterministic flag payoff on the given general instance. -/
protected def value (k : ℕ) (I : General.Instance n) : ℝ :=
  sSup {y | ∃ r : Rule n k, General.Admissible r.policy ∧ General.reward I r.policy = y}

/-- The worst optimal ratio with at most k designated flags. -/
protected def D (k : ℕ) : ℝ :=
  sInf {r | ∃ (n : ℕ) (_ : 0 < n) (I : General.Instance n),
    0 < General.prophet I ∧ Flags.value k I / General.prophet I = r}

/-- Strict exceedance probability at a price. -/
def tail (L : Law) (x : ℝ) : ℝ := L.mean fun v ↦ if x < v then 1 else 0

/-- Expected maximum retaining K and pooling all other labels in a Poisson
stream. Its failure probability is the retained product times the exponential
of minus the total omitted exceedance probability. -/
def proxy (I : Instance n) (K : Finset (Fin n)) : ℝ :=
  ∫ x in Set.Ici (0 : ℝ), 1 - (∏ i ∈ K, (1 - tail (I i) x)) *
    Real.exp (-(∑ i ∈ univ \ K, tail (I i) x))

end ProphetSeparation.Flags
