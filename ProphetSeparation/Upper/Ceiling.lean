module

public import ProphetSeparation.Upper.Path
import Mathlib.Tactic.NormNum

/-!
# Upper bounds for the finite and rank-stream constants

`finite_ceiling` and `poisson_ceiling` use the same 512 intermediate prices.
`Matched.finite_ratio` gives the finite witness itself with a trillion competitors.
-/

public noncomputable section

namespace ProphetSeparation

namespace Upper.Matched

private theorem price_eq : (grid.profile valid).a = 82195529 / 100000000 := by
  change unit grid.S grid.base = _
  norm_num [unit, grid]

theorem positive : 0 < (grid.profile valid).lower (10^24) :=
  lt_of_lt_of_le (by norm_num) benchmark

private theorem witness_bound :
    ∃ E : Envelope (grid.profile valid),
      E.Y 1 + (1 / ((10^12 : ℕ) : ℝ)) * E.cost 1 <
        722635386 / 10^9 * (grid.profile valid).lower (10^24) := by
  obtain ⟨E, ha, hy⟩ := path.envelope
  refine ⟨E, lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left benchmark (by norm_num))⟩
  rw [Envelope.cost, hy, ha, price_eq]
  norm_num [unit, grid]

/-- A finite-support instance with one sure label, a trillion competitors,
and a jackpot of size `10^24`. -/
def instance12 : Instance (10^12 + 1) :=
  (grid.profile valid).witness (N := 10^12) (K := 10^24) (by norm_num) (by norm_num)

/-- The explicit witness has positive benchmark and beats the strict ceiling. -/
theorem finite_ratio : 0 < prophet instance12 ∧
    online instance12 / prophet instance12 < 722635386 / 10^9 := by
  have hp : (grid.profile valid).lower (10^24) ≤ prophet instance12 :=
    (grid.profile valid).witness_prophet _ _
  have h := positive.trans_le hp
  obtain ⟨E, he⟩ := witness_bound
  refine ⟨h, (div_lt_iff₀ h).mpr ?_⟩
  exact (E.finite_le _ _).trans_lt
    (he.trans_le (mul_le_mul_of_nonneg_left hp (by norm_num)))

/-- Transfer to both constants with the competitor count substituted only here. -/
theorem bounds : c_finite < 722635386 / 10^9 ∧ c_poisson ≤ 722635386 / 10^9 := by
  obtain ⟨E, he⟩ := witness_bound
  exact E.ceilings (K := 10^24) (N := 10^12) (by norm_num) (by norm_num) (by norm_num)
    positive he

end Upper.Matched

/-- Strict ceiling for full-information finite-support prophet secretary. -/
theorem finite_ceiling : c_finite < 722635386 / 10^9 := Upper.Matched.bounds.1

/-- Ceiling for the homogeneous Poisson rank process with one sure offer. -/
theorem poisson_ceiling : c_poisson ≤ 722635386 / 10^9 := Upper.Matched.bounds.2

end ProphetSeparation
