module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Finite-support prophet secretary

The laws are public. Sampling the next identity uniformly from those remaining
generates a uniform permutation. Independence allows sampling the value only
when the identity arrives. The prophet sees the whole product draw.
-/

@[expose] public noncomputable section

namespace ProphetSeparation

open Finset

/-- A finite-support probability law on nonnegative real offers.
Only the restriction of `mass` to `support` is used. -/
structure Law where
  support : Finset ℝ
  mass : ℝ → ℝ
  value_nonneg : ∀ v ∈ support, 0 ≤ v
  mass_nonneg : ∀ v ∈ support, 0 ≤ mass v
  total : ∑ v ∈ support, mass v = 1

/-- Expectation under a finite-support law. -/
def Law.mean (L : Law) (f : ℝ → ℝ) : ℝ := ∑ v ∈ L.support, L.mass v * f v

/-- A public list of independent finite-support laws, indexed by identity. -/
abbrev Instance (n : ℕ) := Fin n → Law

/-- Past rejections in reverse arrival order. -/
abbrev History (n : ℕ) := List (Fin n × ℝ)

/-- A stopping policy observes the rejected history, current identity and current value.
The policy may be chosen separately for each instance. -/
abbrev Policy (n : ℕ) := History n → Fin n → ℝ → Bool

/-- An eligibility table, indexed by zero-based position, identity and value. -/
abbrev FirstEligible (n : ℕ) := ℕ → Fin n → ℝ → Bool

variable {n : ℕ}

/-- Stop at the first eligible arrival. Only the length of the history is used. -/
def first (e : FirstEligible n) : Policy n := fun h ↦ e h.length

/-- Uniform next identity followed by a fresh draw from its finite-support law. -/
def nextMean (I : Instance n) (S : Finset (Fin n)) (f : Fin n → ℝ → ℝ) : ℝ :=
  (∑ i ∈ S, (I i).mean (f i)) / S.card

/-- Reward with at most `k` arrivals remaining. Acceptance terminates the recursion. -/
def play (I : Instance n) (π : Policy n) : ℕ → Finset (Fin n) → History n → ℝ
  | 0, _, _ => 0
  | k + 1, S, h => nextMean I S fun i v ↦
      if π h i v then v else play I π k (S.erase i) ((i, v) :: h)

/-- Expected reward of the given policy in the finite-support game. -/
def reward (I : Instance n) (π : Policy n) : ℝ := play I π n univ []

/-- Bellman recursion with the same arrival law, maximizing after observing the offer. -/
def bellman (I : Instance n) : ℕ → Finset (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, S => nextMean I S fun i v ↦ max v (bellman I k (S.erase i))

/-- Optimal online value for the full-information finite-support game. -/
def online (I : Instance n) : ℝ := bellman I n univ

/-- Product expectation over all simultaneous draws from the finite supports. -/
def joint (I : Instance n) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun i ↦ (I i).support), (∏ i, (I i).mass (x i)) * f x

/-- Largest offer, with zero payoff on the empty instance. -/
def best (x : Fin n → ℝ) : ℝ :=
  if h : (univ : Finset (Fin n)).Nonempty then univ.sup' h x else 0

/-- The finite-support prophet benchmark is the expectation of the realized maximum. -/
def prophet (I : Instance n) : ℝ := joint I best

/-- Competitive ratios of finite-support games with positive prophet benchmark. -/
def finiteRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : 0 < n) (I : Instance n), 0 < prophet I ∧ online I / prophet I = r}

/-- Worst-case full-information ratio over finite-support instances. -/
def c_finite : ℝ := sInf finiteRatios

/-- Outstanding identities after the rejected history. -/
def remaining : History n → Finset (Fin n)
  | [] => univ
  | (i, _) :: h => (remaining h).erase i

/-- The policy comparing with the continuation value after deleting the current identity. -/
def optimal (I : Instance n) : Policy n := fun h i v ↦
  let S := (remaining h).erase i
  decide (bellman I S.card S ≤ v)

end ProphetSeparation
