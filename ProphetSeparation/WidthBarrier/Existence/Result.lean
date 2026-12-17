module

public import ProphetSeparation.WidthBarrier.Existence.Attainment
public import ProphetSeparation.WidthBarrier.Existence.Bottom
public import ProphetSeparation.WidthBarrier.Existence.Rows
public import ProphetSeparation.WidthBarrier.Existence.Slices
public import ProphetSeparation.WidthBarrier.Dichotomy
public import ProphetSeparation.WidthBarrier.First
public import ProphetSeparation.SignCert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Existence of a negative depletion slice and consequences for memory

The minimizing game supplies its own crossing times, survival weight and
sequence of slices. The certified sign of the limiting integral gives
a strictly negative term of the sequence. The flag bounds imply that the
adaptive constant is at most the running constant. Transferring the
lower gap bound to the adaptive benchmark uses the reverse comparison.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

/-- The least support price of an attaining game supplies the shrinking
slices. The rate, crossing times and weight all come from that game. -/
theorem sliceLimit_nonempty : Nonempty SliceLimit := by
  obtain ⟨o⟩ := optimum_exists
  obtain ⟨M,B,h,hv⟩ := bottom_geometry o
  obtain ⟨W,s,hs,hw,h₁,h₂,hrow⟩ := h.rows
  obtain ⟨tail,hl⟩ := shrinking_slices M hv
  rw [hrow] at hl
  exact ⟨⟨M,M.g.rate,o.A,B,W,h.domain,hw,h₁,h₂,tail,s,hs,hl⟩⟩

/-- The certified sign gives a strictly negative slice of the minimizer. -/
theorem baseGame_nonempty : Nonempty BaseGame := by
  obtain ⟨p⟩ := sliceLimit_nonempty
  exact ⟨p.toBaseGame SignCert.sign⟩

/-- A finite hard family for the running benchmark.
The conclusion of `hard_family` is unchanged. We apply it
directly to the constructed base game, discharging only `G`. -/
theorem hard_family_running : ∃ p : HardParameters, p.HardFamily c_running :=
  hard_family (Classical.choice baseGame_nonempty)

/-- The fixed-state and designated-record gaps for the running benchmark.
The conclusion of `memory_deficit` is unchanged. We apply it
directly to the constructed base game, discharging only `G`. -/
theorem memory_deficit_running :
    (∀ S : ℕ, 0 < S → memoryBound 0 S < c_running) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, memoryBound k 1 ≤ c_running - a / (1 + k) :=
  memory_deficit (Classical.choice baseGame_nonempty)

/-- The joint state and record obstruction for the running benchmark.
The conclusion of `joint_obstruction` is unchanged. We apply it
directly to the constructed base game, discharging only `G`. -/
theorem joint_obstruction_running :
    ∃ c₂ r : ℝ, 0 < c₂ ∧ 0 < r ∧ ∀ k S : ℕ, 0 < S →
      memoryBound k S ≤ c_running - c₂ / (1 + k + (S:ℝ)^r) :=
  joint_obstruction (Classical.choice baseGame_nonempty)

/-- The two memory gaps under the comparison of competitive constants.
The conclusion of `memory_deficit_adaptive` is unchanged. We apply it
directly to the constructed base game, discharging only `G`.
(H) is equivalent to c_running = c_adaptive, by c_adaptive_le_c_running. -/
theorem memory_deficit_of_comparison (Hcmp : c_running ≤ c_adaptive) :
    (∀ S : ℕ, 0 < S → memoryBound 0 S < c_adaptive) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, memoryBound k 1 ≤ c_adaptive - a / (1 + k) :=
  memory_deficit_adaptive (Classical.choice baseGame_nonempty) Hcmp

/-- The joint obstruction under the comparison of competitive constants.
The conclusion of `joint_obstruction_adaptive` is unchanged. We apply it
directly to the constructed base game, discharging only `G`.
(H) is equivalent to c_running = c_adaptive, by c_adaptive_le_c_running. -/
theorem joint_obstruction_of_comparison (Hcmp : c_running ≤ c_adaptive) :
    ∃ c₂ r : ℝ, 0 < c₂ ∧ 0 < r ∧ ∀ k S : ℕ, 0 < S →
      memoryBound k S ≤ c_adaptive - c₂ / (1 + k + (S:ℝ)^r) :=
  joint_obstruction_adaptive (Classical.choice baseGame_nonempty) Hcmp

/-- Matching memory rates under the comparison of competitive constants.
The conclusion of `matching_rates_of_three_le` is unchanged. We apply it
directly to the constructed base game, discharging only `G`.
(H) is equivalent to c_running = c_adaptive, by c_adaptive_le_c_running. -/
theorem matching_rates_of_comparison (Hcmp : c_running ≤ c_adaptive) :
    MatchingRates (fun _ ↦ TwoPopulations) ∧
      ∀ d : ℕ, 3 ≤ d → MatchingRates (fun _ ↦ LawTypes d) :=
  matching_rates_of_three_le (Classical.choice baseGame_nonempty) Hcmp

end ProphetSeparation.WidthBarrier

namespace ProphetSeparation
open Filter
open scoped Topology

/-- The running gap for designated records applies also to positional flags. -/
theorem Flags.running_deficit :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, a / (1 + k) ≤ c_running - Flags.D k := by
  obtain ⟨a, ha, h⟩ := WidthBarrier.memory_deficit_running.2
  exact ⟨a, ha, fun k ↦ le_sub_comm.mp ((Flags.D_le_memoryBound k).trans (h k))⟩

/-- As the flag budget grows, the lower bounds for the flag guarantee
approach the adaptive constant while staying below the running constant. -/
theorem c_adaptive_le_c_running : c_adaptive ≤ c_running := by
  have ht : Tendsto (fun k : ℕ ↦ 1 / (4 * (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hl : Tendsto (fun k : ℕ ↦ c_adaptive / (1 + 1 / (4 * (k : ℝ)))) atTop
      (𝓝 c_adaptive) := by
    simpa only [add_zero, div_one, Pi.div_def] using
      (tendsto_const_nhds (x := c_adaptive)).div (ht.const_add 1) (by simp)
  obtain ⟨a, ha, h⟩ := Flags.running_deficit
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (Flags.c_adaptive_div_le_D hk).trans
    (sub_nonneg.mp ((div_nonneg ha.le (by positivity)).trans (h k)))

/-- Under the reverse comparison the flag deficit has matching reciprocal
bounds. The upper bound is the additive form of the flag guarantee.
(H) is equivalent to c_running = c_adaptive, by c_adaptive_le_c_running. -/
theorem Flags.adaptive_deficit (Hcmp : c_running ≤ c_adaptive) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, 1 ≤ k →
      a / (1 + k) ≤ c_adaptive - Flags.D k ∧ c_adaptive - Flags.D k ≤ c_adaptive / (4*k + 1) := by
  obtain ⟨a, ha, h⟩ := Flags.running_deficit
  refine ⟨a, ha, fun k hk ↦ ⟨(h k).trans (sub_le_sub Hcmp le_rfl), ?_⟩⟩
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ c_adaptive - c_adaptive / (1 + 1 / (4 * (k : ℝ))) :=
      sub_le_sub_left (Flags.c_adaptive_div_le_D hk) _
    _ = _ := by field_simp; ring

end ProphetSeparation
