module

public import ProphetSeparation.Embedding
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Memory budgets with independent arrival dates

`Controller` separates writable state from designated history. The budgets
`Bits` and `flagBudgetMin` use the unrestricted benchmark `c_adaptive`. The comparison
with positional policies is given by `timedReward_liftPolicy` in the bridge module.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WidthBarrier
open MeasureTheory Finset
variable {n k S : ℕ}

/-- Grouping into at most `d` common laws. -/
def LawTypes (d : ℕ) (I : General.Instance n) : Prop :=
  ∃ c : Fin n → Fin d, ∀ i j, c i = c j → I.law i = I.law j

/-- A specified label has a known deterministic value. -/
def SureOffer (I : General.Instance n) (s : Fin n) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ I.law s = Measure.dirac a

/-- One known sure offer and identically distributed rivals. -/
def OnePopulation (I : General.Instance n) : Prop :=
  ∃ s, SureOffer I s ∧ ∀ i j, i ≠ s → j ≠ s → I.law i = I.law j

/-- Two nonempty populations of the specified sizes beside a sure label. -/
def Populations (I : General.Instance n) (s : Fin n) (m N : ℕ) : Prop :=
  SureOffer I s ∧ 0 < m ∧ 0 < N ∧ ∃ A B : Finset (Fin n),
    A.card = m ∧ B.card = N ∧ Disjoint A B ∧ A ∪ B = univ.erase s ∧
    (∀ i ∈ A, ∀ j ∈ A, I.law i = I.law j) ∧ (∀ i ∈ B, ∀ j ∈ B, I.law i = I.law j)

/-- One sure label and two nonempty populations. The three laws may coincide. -/
def TwoPopulations (I : General.Instance n) : Prop := ∃ s m N, Populations I s m N

/-- A vector indexed by labels. -/
abbrev Draw (n : ℕ) := Fin n → ℝ
/-- The identity, date and value of one arrival. -/
abbrev Timed (n : ℕ) := Fin n × ℝ × ℝ
/-- A decision on the newest-first history and the current observation. -/
abbrev TimedPolicy (n : ℕ) := List (Timed n) → Fin n → ℝ → ℝ → Bool

/-- Independent uniform dates and independent offers with the instance laws. -/
def sampleLaw (I : General.Instance n) : Measure (Draw n × Draw n) :=
  (Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))).prod (Measure.pi I.law)

/-- Stop at the first acceptance along this list of labels. -/
def playTimed (π : TimedPolicy n) (t x : Draw n) :
    List (Timed n) → List (Fin n) → ℝ
  | _, [] => 0
  | h, i :: is => if π h i (t i) (x i) then x i
      else playTimed π t x ((i, t i, x i) :: h) is

/-- Payoff on one realization. The sorting permutation breaks ties by identity. -/
def payoff (π : TimedPolicy n) (z : Draw n × Draw n) : ℝ :=
  playTimed π z.1 z.2 [] (List.ofFn (Tuple.sort z.1))

/-- Mean payoff under independent dates and values. -/
def timedReward (I : General.Instance n) (π : TimedPolicy n) : ℝ :=
  ∫ z, payoff π z ∂sampleLaw I

/-- Run a positional policy unchanged, ignoring all dates. -/
def liftPolicy (π : Policy n) : TimedPolicy n :=
  fun h i _ v ↦ π (h.map fun p ↦ (p.1, p.2.2)) i v

/-- Per-label presence, zero-based rank, date and value. The measurable space is the
product over labels and fields, with discrete `Bool` and `ℕ` and Borel `ℝ`. -/
abbrev Record (n : ℕ) := Fin n → Bool × ℕ × ℝ × ℝ

/-- Only designated labels and any separately granted free label are recorded. -/
def record (A : Finset (Fin n)) : List (Timed n) → Record n
  | [] => fun _ ↦ (false, 0, 0, 0)
  | (i,t,v) :: h => fun j ↦ if j = i ∧ i ∈ A then (true, h.length, t, v) else record A h j

/-- A deterministic controller chosen for a given instance. The input includes dates.
`none` means stop, and `some` gives the new writable state after rejection. The Borel
condition uses the product measurable space of the record, date and value. -/
structure Controller (n k S : ℕ) where
  K : Finset (Fin n)
  budget : K.card ≤ k
  init : Fin S
  step : ℕ → Fin S → Record n → Fin n → ℝ → ℝ → Option (Fin S)
  borel : ∀ r y i a, MeasurableSet {z : Record n × ℝ × ℝ | step r y z.1 i z.2.1 z.2.2 = a}

/-- The free sure label, when granted for a lower bound, costs no designation. -/
def visible (C : Controller n k S) (free : Option (Fin n)) :=
  C.K ∪ free.toFinset

/-- State after the given observations. A past stop is absorbing. -/
def Controller.state (C : Controller n k S) (free : Option (Fin n)) :
    List (Timed n) → Option (Fin S)
  | [] => some C.init
  | (i,t,v) :: h => (C.state free h).bind fun y ↦
      C.step h.length y (record (visible C free) h) i t v

/-- The timed decision induced by the controller. -/
def Controller.policy (C : Controller n k S) (free : Option (Fin n)) : TimedPolicy n :=
  fun h i t v ↦ (C.state free ((i,t,v) :: h)).isNone

/-- A positional controller is invariant under changes to the current date
and every recorded date, with presence, rank and value held fixed. Upper bounds
construct such controllers. Lower bounds allow controllers to read dates. -/
def Controller.dateFree (C : Controller n k S) : Prop :=
  ∀ r y (a b : Record n) i t u v,
    (∀ j, (a j).1 = (b j).1 ∧ (a j).2.1 = (b j).2.1 ∧ (a j).2.2.2 = (b j).2.2.2) →
    C.step r y a i t v = C.step r y b i u v

/-- A one-state rule only using presence flags. Lower bounds allow current dates. -/
def Controller.flagsOnly (C : Controller n k 1) : Prop :=
  ∀ r y i t v (a b : Record n), (∀ j, (a j).1 = (b j).1) →
    C.step r y a i t v = C.step r y b i t v

/-- Expected payoff with the given free history allowance. -/
def Controller.reward (C : Controller n k S) (I : General.Instance n)
    (free : Option (Fin n)) := timedReward I (C.policy free)

/-- Average of fixed-seed payoffs. The designation can vary with the seed. -/
def seedReward {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Ω → Controller n k S) (I : General.Instance n) (free : Option (Fin n)) :=
  ∫ ω, (C ω).reward I free ∂μ

/-- A class of instances of size `n`. -/
abbrev ClassAt (n : ℕ) := General.Instance n → Prop

/-- Minimum writable bits for the global target, with no designated records.
The lower bounds allow dates. Feasibility is required to interpret the infimum. -/
def Bits (F : ClassAt n) (ε : ℝ) : ℕ :=
  sInf {b : ℕ | ∀ I, F I → 0 < General.prophet I →
    ∃ C : Controller n 0 (2 ^ b), (c_adaptive - ε) * General.prophet I ≤ C.reward I none}

/-- Minimum designation budget for presence flags, allowing current dates.
Feasibility is required to interpret the infimum. -/
def flagBudgetMin (F : ClassAt n) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∀ I, F I → 0 < General.prophet I →
    ∃ C : Controller n k 1, C.flagsOnly ∧
      (c_adaptive - ε) * General.prophet I ≤ C.reward I none}

/-- Worst optimal ratio over finite supports with no free sure history. -/
def memoryBound (k S : ℕ) : ℝ :=
  sInf {r | ∃ (n : ℕ) (_ : 0 < n) (I : Instance n), 0 < prophet I ∧
    r = sSup (Set.range fun C : Controller n k S ↦ C.reward (General.embed I) none / prophet I)}

/-- Common size and accuracy scale, including the exact target. -/
def budgetScale (n : ℕ) (ε : ℝ) : ℝ := if ε = 0 then n else min (n : ℝ) (1 / ε)
/-- Sufficient number of flags with half the error reserved for approximation. -/
def flagBudget (n : ℕ) (ε : ℝ) : ℕ := if ε = 0 then n else min n ⌈1 / (2 * ε)⌉₊

end ProphetSeparation.WidthBarrier
