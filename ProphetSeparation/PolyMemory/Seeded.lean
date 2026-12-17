module

public import ProphetSeparation.PolyMemory.Lower

/-!
# Rank-only memory bounds with an independent seed

The instance is fixed before the seed space and family are chosen.
Each family has a fixed seed whose reward is at least its mean, so both
`rank_only_lower_seeded` and `rank_only_relative_seeded` retain the deterministic bounds.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.PolyMemory

open WidthBarrier MeasureTheory Real

/-- Absolute regret bound for randomized controllers with integrable fixed-seed rewards. -/
theorem rank_only_lower_seeded (β : ℝ) (hβ : 6 < β) :
    ∃ b c D : ℝ, 0 < b ∧ 0 < c ∧ 0 < D ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∃ k : ℕ, (k:ℝ) ≤ D * log m ∧ ∀ L : ℕ, 0 < L → ∀ z : ℕ,
    let n := 2*m*L+k+1+z
    ∃ I : Instance n, (Set.range I).ncard ≤ m+k+2 ∧
    (∀ i, ∀ v ∈ (I i).support, v ≤ 1 ∧ (∃ q : ℚ, v = q) ∧ ∃ q : ℚ, (I i).mass v = q) ∧
    0 < General.online (General.embed I) ∧
    ∀ S : ℕ, (S : ℝ) ≤ 2 ^ (b * m * logb 2 ((L:ℝ)+1)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (family : Ω → Controller n 0 S),
        Integrable (fun ω ↦ (family ω).reward (General.embed I) none) μ →
        c * (m:ℝ)^(-β) / (L:ℝ)^2 ≤
          General.online (General.embed I) - seedReward μ family (General.embed I) none := by
  obtain ⟨b,c,D,hb,hc,hD,m₀,h⟩ := rank_only_lower β hβ
  refine ⟨b,c,D,hb,hc,hD,m₀,?_⟩
  intro m hm
  obtain ⟨k,hk,h'⟩ := h m hm
  refine ⟨k,hk,?_⟩
  intro L hL z
  obtain ⟨I,hi,hv,hp,hreg⟩ := h' L hL z
  refine ⟨I,hi,hv,hp,?_⟩
  intro S hS Ω _ μ _ family hint
  obtain ⟨ω,hω⟩ := seed_dominated (General.embed I) none μ family hint
  exact (hreg S hS (family ω)).trans (sub_le_sub_left hω _)

/-- Relative reward bound for randomized controllers with integrable fixed-seed rewards. -/
theorem rank_only_relative_seeded (β : ℝ) (hβ : 6 < β) :
    ∃ b c D : ℝ, 0 < b ∧ 0 < c ∧ 0 < D ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∃ k : ℕ, (k:ℝ) ≤ D * log m ∧ ∀ L : ℕ, 0 < L → ∀ z : ℕ,
    let n := 2*m*L+k+1+z
    ∃ I : Instance n, (Set.range I).ncard ≤ m+k+2 ∧
    (∀ i, ∀ v ∈ (I i).support, v ≤ 1 ∧ (∃ q : ℚ, v = q) ∧ ∃ q : ℚ, (I i).mass v = q) ∧
    0 < General.online (General.embed I) ∧
    ∀ S : ℕ, (S : ℝ) ≤ 2 ^ (b * m * logb 2 ((L:ℝ)+1)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (family : Ω → Controller n 0 S),
        Integrable (fun ω ↦ (family ω).reward (General.embed I) none) μ →
        seedReward μ family (General.embed I) none ≤
          (1 - c * (m:ℝ)^(-β) / (L:ℝ)^2) * General.online (General.embed I) := by
  obtain ⟨b,c,D,hb,hc,hD,m₀,h⟩ := rank_only_relative β hβ
  refine ⟨b,c,D,hb,hc,hD,m₀,?_⟩
  intro m hm
  obtain ⟨k,hk,h'⟩ := h m hm
  refine ⟨k,hk,?_⟩
  intro L hL z
  obtain ⟨I,hi,hv,hp,hreg⟩ := h' L hL z
  refine ⟨I,hi,hv,hp,?_⟩
  intro S hS Ω _ μ _ family hint
  obtain ⟨ω,hω⟩ := seed_dominated (General.embed I) none μ family hint
  exact hω.trans (hreg S hS (family ω))

end ProphetSeparation.PolyMemory
