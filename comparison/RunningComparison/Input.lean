module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The finite approximation input

This comparison uses Navneel Singhal, arXiv:2612.26657v1, Corollary 13.1.
His universal comparison gives a lower bound on each enlarged game's ratio
by the unrestricted finite infimum. His restricted comparison, theorem `c = C`
and limiting pair identify that infimum with the one for bounded restricted streams
in his policy model. His `C` is the anchored finite constant. Neither comparison
is an additional hypothesis here.

We identify finite Bellman values and pass to first-event limits in the parent
library, allowing unbounded marks of finite first moment. The memory bounds
also use the parent library's independent negative depletion slice.

The table refers to revision `9672160e9d59da4eb36fb8717f40949e48035e1a`.
Paths start at `lean/ProphetSecretary/`. Binder order includes section variables.
The restricted game projections use unit drift. `Approximation` states the last
field with the symbols of Singhal's theorem bound explicitly.

| Field | Declaration in Sharp | File and line | Use |
| --- | --- | --- | --- |
| c | c | Model.lean:66 | Unrestricted ratio limit |
| psAt | psAt | Model.lean:65 | Fixed horizon in the finite comparison |
| secretary | secretary | Model.lean:53 | Online value in both comparisons |
| bellman | bellman | Model.lean:60 | Recursion on pending sets |
| maxLaw | maxLaw | Games.lean:140 | Law of a slot |
| V | IID.Finite.V | Proofs/IID/Recursion.lean:19 | Solo grid values |
| U | IID.Finite.U | Proofs/IID/Recursion.lean:23 | Pending grid values |
| restrictedValue | Game.V | Games.lean:94,137 | Limiting pair, numerator |
| restrictedBenchmark | Game.P | Games.lean:79,137 | Limiting pair, denominator |
| bellman_eq | bellman.eq_1 | Model.lean:60 | Match the two recursions |
| V_zero | IID.Finite.V.eq_1 | Proofs/IID/Recursion.lean:20 | Solo initial value |
| V_succ | IID.Finite.V.eq_2 | Proofs/IID/Recursion.lean:21 | Solo update |
| U_zero | IID.Finite.U.eq_1 | Proofs/IID/Recursion.lean:24 | Pending initial value |
| U_succ | IID.Finite.U.eq_2 | Proofs/IID/Recursion.lean:25 | Pending update |
| bellman_value | PS.bellman_value | Proofs/Finite.lean:13 | Identify the online optimum |
| c_le_psAt | PS.Finite.c_le_psAt | Proofs/Finite/Half.lean:231 | First infimum bound |
| psAt_le | PS.Finite.psAt_le | Proofs/Finite/Half.lean:237 | Bound by an instance |
| maxLaw_prob | PS.Slots.maxLaw_prob | Proofs/Games/Slots.lean:48 | Slot probability |
| maxLaw_Iic | PS.Slots.maxLaw_Iic | Proofs/Games/Slots.lean:57 | Open upper tail |
| maxLaw_Iic_neg | PS.Slots.maxLaw_Iic_neg | Proofs/Games/Slots.lean:79 | Nonnegative slots |
| inv_finite | PS.Slots.inv_finite | Proofs/Games/Slots.lean:99 | Scaled intensity |
| secretary_eq | IID.Finite.secretary_eq | Proofs/IID/Recursion.lean:78 | Online grid endpoint |
| prophet_eq | IID.Finite.prophet_eq | Proofs/IID/Recursion.lean:168 | Prophet integral |
| step_integrable | IID.Finite.step_integrable | Proofs/IID/Recursion.lean:188 | Gain estimate |
| top_integrable | IID.Finite.top_integrable | Proofs/IID/Recursion.lean:133 | Layer cake |
| height_limit | PS.Approximation.height_limit | Proofs/Games/Approximation.lean:22 | Prize limit |
| marks_total | Game.Prize.marks_total | Proofs/Games/Prize.lean:121 | Tail mass bound |
| finite_approximations | PS.finite_approximations | Proofs/Assembly.lean:41 | Pair and limit |
-/

@[expose] public noncomputable section
namespace RunningComparison
open MeasureTheory Set Filter Real
open scoped Topology ENNReal

/-- A measure on the offer amounts. -/
abbrev Law := Measure ℝ

/-- Marginal laws of a finite independent family. -/
abbrev Family (n : ℕ) := Fin n → Law

/-- A nonnegative, integrable probability law. -/
def Offer (μ : Law) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧ Integrable id μ

/-- Maximum of a finite sample with outside option `b`. -/
def top {n : ℕ} (b : ℝ) (x : Fin n → ℝ) : ℝ := sSup (insert b (range x))

/-- Prophet value with a zero outside option. -/
def prophet {n : ℕ} (X : Family n) : ℝ := ∫ x, top 0 x ∂Measure.pi X

/-- The positive-benchmark domain for a finite ratio. -/
def Valid {n : ℕ} (X : Family n) : Prop :=
  0 < n ∧ (∀ i, Offer (X i)) ∧ 0 < prophet X

/-- One sure offer followed in the indexing by IID rivals. -/
def anchored (n : ℕ) (a : ℝ) (μ : Law) : Family (n + 1) :=
  Fin.cases (Measure.dirac a) (fun _ ↦ μ)

/-- Expected maximum of IID offers with a sure price. -/
def P (μ : Law) (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x, top a x ∂Measure.pi (fun _ : Fin n ↦ μ)

/-- Bellman update for one remaining independent draw. -/
def step (μ : Law) (z : ℝ) : ℝ := ∫ x, max x z ∂μ

/-- The fourth-root prize height in Corollary 13.1. -/
def height (m : ℕ) : ℝ := (m : ℝ) ^ (1 / 4 : ℝ)

/-- A prize at height H that contributes expected total amount J when H is positive. -/
def marks (J H : ℝ) : Law := ENNReal.ofReal (J / H) • Measure.dirac H

/-- Finite mass on bounded positive amounts. -/
def positiveMarks (ν : Law) (B : ℝ) : Prop :=
  ν univ < ⊤ ∧ (∀ᵐ x ∂ν, x ∈ Ioc 0 B)

/-- The unit-drift pair of Trials.lean, lines 40–41. Here d is the sure price. -/
def limiting (value benchmark : ℝ → Law → ℝ) (c d : ℝ) (ν : Law) : Prop :=
  0 < d ∧ (∃ B, positiveMarks ν B) ∧ ν.real univ ∈ Ioo 0.04 0.65 ∧
    value d ν = c * benchmark d ν

/-- The law in Trials.lean, lines 42–44, including the totalized index zero. -/
def approximant (maxLaw : Law → Law) (d : ℝ) (ν : Law) (m : ℕ) : Family (m + 1) :=
  anchored m d (maxLaw ((m : ℝ≥0∞)⁻¹ • (ν + marks 1 (height m))))

/-- Singhal's finite approximations, with the symbols of his theorem bound explicitly. -/
def Approximation (limiting : ℝ → Law → Prop) (approximant : ℝ → Law → (m : ℕ) → Family (m+1))
    (secretary : {n : ℕ} → Family n → ℝ) (c : ℝ) : Prop :=
  (∃ d ν, limiting d ν) ∧
    ∀ d ν, limiting d ν →
      Tendsto (fun m => secretary (approximant d ν m) / prophet (approximant d ν m)) atTop (𝓝 c)

/-- The four limits hold for every model satisfying these finite identities.
They need no comparison, limiting pair, or fact about an infimum. -/
structure FiniteIdentities where
  secretary : {n : ℕ} → Family n → ℝ
  maxLaw : Law → Law
  V : Law → ℕ → ℝ
  U : Law → ℝ → ℕ → ℝ
  V_zero (μ : Law) : V μ 0 = 0
  V_succ (μ : Law) (n : ℕ) : V μ n.succ = step μ (V μ n)
  U_zero (μ : Law) (d : ℝ) : U μ d 0 = d
  U_succ (μ : Law) (d : ℝ) (n : ℕ) :
    U μ d n.succ = (((n:ℝ)+1) * step μ (U μ d n) + max d (V μ (n+1))) / ((n:ℝ)+2)
  maxLaw_prob (ν : Law) [IsFiniteMeasure ν] : IsProbabilityMeasure (maxLaw ν)
  maxLaw_Iic (ν : Law) [IsFiniteMeasure ν] {x : ℝ} (hx : 0 ≤ x) :
    maxLaw ν (Iic x) = ENNReal.ofReal (exp (-ν.real (Ioi x)))
  maxLaw_Iic_neg (ν : Law) {x : ℝ} (hx : x < 0) : maxLaw ν (Iic x) = 0
  inv_finite (ν : Law) [IsFiniteMeasure ν] {m : ℕ} (hm : 1 ≤ m) :
    IsFiniteMeasure ((m : ℝ≥0∞)⁻¹ • ν)
  secretary_eq {d : ℝ} {μ : Law} (n : ℕ) (hd : 0 ≤ d) (hμ : Offer μ) :
    secretary (anchored n d μ) = U μ d n
  prophet_eq {d : ℝ} {μ : Law} (n : ℕ) (hd : 0 ≤ d) (hμ : Offer μ) :
    prophet (anchored n d μ) = P μ d n
  step_integrable {μ : Law} (hμ : Offer μ) (b : ℝ) : Integrable (fun x => max x b) μ
  top_integrable {n : ℕ} {X : Family n} (h : ∀ i, Offer (X i)) (b : ℝ) :
    Integrable (top (n:=n) b) (Measure.pi X)
  height_limit : Tendsto height atTop atTop
  marks_total {H J : ℝ} (hJ : 0 ≤ J) (hp : 0 < H) : (marks J H).real univ = J/H

/-- The comparison holds for every inhabitant. The table imposes no constraints.
Only a field assignment to Singhal's declarations establishes that correspondence. -/
structure FiniteModel extends FiniteIdentities where
  c : ℝ
  psAt : ℕ → ℝ
  bellman : {n : ℕ} → Family n → Finset (Fin n) → ℝ
  restrictedValue : ℝ → Law → ℝ
  restrictedBenchmark : ℝ → Law → ℝ
  bellman_eq {n : ℕ} (X : Family n) (S : Finset (Fin n)) :
    bellman X S = (∑ i : S, ∫ y, max y (bellman X (S.erase i)) ∂X i) / S.card
  bellman_value (n : ℕ) (X : Family n) (h : ∀ i, Offer (X i)) :
    secretary X = bellman X Finset.univ
  c_le_psAt (n : ℕ) (hn : 0 < n) : c ≤ psAt n
  psAt_le {n : ℕ} (X : Family n) (hv : Valid X) : psAt n ≤ secretary X / prophet X
  finite_approximations :
    Approximation (limiting restrictedValue restrictedBenchmark c) (approximant maxLaw) @secretary c

/-- The explicit input to the conditional comparison. Its witness binds all the
theorems in the table to the same finite model. -/
def UpstreamFiniteApproximation : Prop := Nonempty FiniteModel

/-!
## Reproducing the assignment

The upstream archive at `9672160e9d59da4eb36fb8717f40949e48035e1a` has no
licence file. This interface restates statements only. To discharge the
hypothesis in a separate project, import the proof archive at that revision
and assign its declarations to the fields in the table, using the two
projections of `Sharp.restricted d ν 1` for the restricted game.
-/

end RunningComparison
