module

public import ProphetSeparation.WidthBarrier.Improvement
public import ProphetSeparation.WidthBarrier.Parameters

/-!
# The width barrier and three-law memory budgets

The upper bounds `one_bit` and `upper_budgets` are unconditional. The finite
hard family uses a base game with a negative depletion slice. In particular,
its reference calculation uses the integral equations directly. It requires
no identification of their solution with a continuous-policy optimum.

Comparisons with the adaptive infimum take an explicit comparison hypothesis.
In `WidthBarrier.Existence.Result`, `baseGame_nonempty` proves that the
required base game exists. The bounds for the running benchmark therefore
hold unconditionally.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Real

/-- One set of constants works for every population size, every controller
budget in the indicated range and every designation. The controller receives
the history of the sure label for free. -/
theorem hard_family (G : BaseGame) : ∃ p : HardParameters, p.HardFamily c_running :=
  hard_of_strips G (strip_improvement G)

/-- The same witness defeats all randomized controllers with integrable
fixed-seed rewards. The seed may also choose the designation set. -/
theorem Obstruction.seeded {c K W loss : ℝ} {n m N : ℕ}
    (h : Obstruction c n m N K W loss) :
    ∃ (I : Instance n) (s : Fin n), 0 < prophet I ∧ Populations (General.embed I) s m N ∧
      ∀ k S : ℕ, 0 < S → k ≤ K → S ≤ W →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (family : Ω → Controller n k S),
        Integrable (fun ω ↦ (family ω).reward (General.embed I) (some s)) μ →
        seedReward μ family (General.embed I) (some s) / prophet I ≤ c - loss := by
  obtain ⟨I,s,hp,hpop,hr⟩ := h
  refine ⟨I,s,hp,hpop,?_⟩
  intro k S hS hk hw Ω _ μ _ family hi
  obtain ⟨ω,hω⟩ := seed_dominated (General.embed I) (some s) μ family hi
  exact (div_le_div_of_nonneg_right hω hp.le).trans (hr k S hS hk hw (family ω))

/-- Choose constants once for the fixed-size and all-size consequences. -/
def BaseGame.parameters (G : BaseGame) := (hard_family G).choose

theorem BaseGame.hard (G : BaseGame) : G.parameters.HardFamily c_running :=
  (hard_family G).choose_spec

variable (G : BaseGame) {n : ℕ} {ε : ℝ}

/-- The size is exact and the error may be zero. -/
theorem fixed_obstruction (hn : G.parameters.firstSize ≤ n) (he : 0 ≤ ε) :
    let p := G.parameters
    Obstruction c_running n (p.special n ε) (p.background n ε)
      (p.α*p.special n ε) ((p.special n ε:ℝ)^p.β) (p.c₀/p.special n ε) :=
  G.parameters.fixed_size G.hard hn he

/-- Above the explicit floor threshold, comparison gives strict failure of
the adaptive target on a single finite-support instance. -/
theorem fixed_obstruction_adaptive (Hcmp : c_running ≤ c_adaptive)
    (hn : G.parameters.firstSize ≤ n) (he : 0 ≤ ε)
    (ht : 2*G.parameters.m₀ / G.parameters.fraction ≤ budgetScale n ε) :
    let p := G.parameters
    ∃ (I : Instance n) (s : Fin n), 0 < prophet I ∧
      Populations (General.embed I) s (p.special n ε) (p.background n ε) ∧
      ∀ k S : ℕ, 0 < S → k ≤ p.α*p.special n ε → S ≤ (p.special n ε:ℝ)^p.β →
        ∀ C : Controller n k S,
          C.reward (General.embed I) (some s) / prophet I < c_adaptive - ε :=
  G.parameters.fixed_shortfall G.hard Hcmp hn he ht

/-- A linear designation allowance and a polynomial number of states still
leave a reciprocal-in-size deficit at all sufficiently large sizes. -/
theorem linear_obstruction (hn : ⌈G.parameters.cutoff⌉₊ ≤ n) :
    let p := G.parameters
    Obstruction c_running n (p.special n 0) (p.background n 0)
      (p.α * (p.fraction/2) * n) ((n:ℝ) ^ (p.β/2)) (p.c₀/n) :=
  G.parameters.linear_gap G.hard hn

include G

/-- Simultaneous obstruction over all sizes, relative to the running game. -/
theorem joint_obstruction :
    ∃ c₂ r : ℝ, 0 < c₂ ∧ 0 < r ∧ ∀ k S : ℕ, 0 < S →
      memoryBound k S ≤ c_running - c₂ / (1 + k + (S:ℝ)^r) :=
  G.parameters.joint_gap G.hard

theorem joint_obstruction_adaptive (Hcmp : c_running ≤ c_adaptive) :
    ∃ c₂ r : ℝ, 0 < c₂ ∧ 0 < r ∧ ∀ k S : ℕ, 0 < S →
      memoryBound k S ≤ c_adaptive - c₂ / (1 + k + (S:ℝ)^r) :=
  G.parameters.joint_gap_adaptive G.hard Hcmp

/-- At every fixed state budget there is a strict gap, even allowing
the current date. Designated records alone leave a reciprocal deficit. -/
theorem memory_deficit :
    (∀ S : ℕ, 0 < S → memoryBound 0 S < c_running) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, memoryBound k 1 ≤ c_running - a / (1 + k) :=
  G.parameters.consequences G.hard

theorem memory_deficit_adaptive (Hcmp : c_running ≤ c_adaptive) :
    (∀ S : ℕ, 0 < S → memoryBound 0 S < c_adaptive) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, memoryBound k 1 ≤ c_adaptive - a / (1 + k) :=
  G.parameters.consequences_adaptive G.hard Hcmp

/-- With a sure offer and two ordinary populations, and also for any fixed
allowance of at least three laws, the bit budget grows logarithmically and
the flag budget grows linearly in the common size and accuracy scale.
Only the lower bounds use the base game and the comparison hypothesis.
For the single population case see `one_bit`. -/
theorem matching_rates_of_three_le (Hcmp : c_running ≤ c_adaptive) :
    MatchingRates (fun _ ↦ TwoPopulations) ∧
      ∀ d : ℕ, 3 ≤ d → MatchingRates (fun _ ↦ LawTypes d) :=
  ⟨G.parameters.two_rates G.hard Hcmp,fun _ hd ↦ G.parameters.law_rates G.hard Hcmp hd⟩

end ProphetSeparation.WidthBarrier
