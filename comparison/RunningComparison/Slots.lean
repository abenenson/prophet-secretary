module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import RunningComparison.Input
public import ProphetSeparation.WidthBarrier.Existence.Truncate
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite approximations by Poisson maxima

Under `FiniteIdentities`, `slot_offer` gives integrability from the first moment using `slot_cdf`.
`finite_values` and `finiteGame_unit` identify the finite game and its values
with the corresponding objects in Singhal's finite approximation.
-/

@[expose] public noncomputable section
namespace RunningComparison
open MeasureTheory Set Filter
open scoped ENNReal Topology
open ProphetSeparation (RunningGame)
variable (M : FiniteIdentities)

/-- The stream augmented by rare prizes representing the running reward. -/
def augmented (g : RunningGame) (m : ℕ) : Law :=
  g.Λ + marks g.d (height m)

/-- The maximum in one of the equally weighted Poisson slots. -/
def slot (g : RunningGame) (m : ℕ) : Law :=
  M.maxLaw ((m : ℝ≥0∞)⁻¹ • augmented g m)

/-- The sure price together with the independent slot maxima. -/
def finiteGame (g : RunningGame) (m : ℕ) : Family (m+1) :=
  anchored m g.a (slot M g m)

/-- The inclusive CDF of a Poisson maximum uses the open upper tail. -/
theorem maxLaw_cdf (ν : Law) [IsFiniteMeasure ν] {x : ℝ} (hx : 0 ≤ x) :
    (M.maxLaw ν).real (Iic x) = Real.exp (-ν.real (Ioi x)) := by
  rw [measureReal_def, M.maxLaw_Iic ν hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Adding a prize of finite intensity gives a finite measure. -/
theorem augmented_finite (g : RunningGame) (m : ℕ) : IsFiniteMeasure (augmented g m) := by
  let H := height m
  let := (Measure.dirac H).smul_finite (ENNReal.ofReal_ne_top (r := g.d / H))
  unfold augmented marks
  infer_instance

/-- The augmented tail has finite integral over positive thresholds. -/
theorem augmented_tail_integrable (g : RunningGame) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun x ↦ (augmented g m).real (Ioi x)) (Ioi 0) := by
  let H := height m
  have hH : 0 < H := by
    unfold H height
    positivity
  have hi : Integrable id (Measure.dirac H) := integrable_dirac (by finiteness)
  let G : RunningGame := { g with
    Λ := augmented g m
    finite := augmented_finite g m
    positive := ae_add_measure_iff.mpr ⟨g.positive, Measure.ae_smul_measure (by simpa using hH) _⟩
    moment := g.moment.add_measure (hi.smul_measure ENNReal.ofReal_ne_top) }
  exact ProphetSeparation.WidthBarrier.tail_mass_integrable G

/-- The CDF of a slot maximum, including the empty-slot mass at zero. -/
theorem slot_cdf (g : RunningGame) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (slot M g m).real (Iic x) = Real.exp (-((augmented g m).real (Ioi x)) / (m : ℝ)) := by
  let := augmented_finite g m
  let := M.inv_finite (augmented g m) hm
  rw [slot, maxLaw_cdf M _ hx, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_inv_mul, mul_neg]

/-- One slot is a legal offer even when the original marks are unbounded. -/
theorem slot_offer (g : RunningGame) {m : ℕ} (hm : 1 ≤ m) :
    Offer (slot M g m) := by
  let := augmented_finite g m
  let ν := (m : ℝ≥0∞)⁻¹ • augmented g m
  let := M.inv_finite (augmented g m) hm
  let hp : IsProbabilityMeasure (slot M g m) := M.maxLaw_prob ν
  have hn : 0 ≤ᵐ[slot M g m] (id : ℝ → ℝ) := by
    have hall : ∀ᵐ x ∂slot M g m, ∀ q : ℚ, (q : ℝ) < 0 → (q : ℝ) < x := by
      rw [ae_all_iff]
      intro q
      by_cases hq : (q : ℝ) < 0
      · have h : ∀ᵐ x ∂slot M g m, (q : ℝ) < x := by
          rw [ae_iff]
          simpa only [not_lt, Iic, slot, ν] using M.maxLaw_Iic_neg ν hq
        exact h.mono fun _ hx _ ↦ hx
      exact ae_of_all _ fun _ h ↦ (hq h).elim
    filter_upwards [hall] with x hx
    change 0 ≤ x
    by_contra! h
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
    exact (hx q h₂).not_ge h₁.le
  refine ⟨hp, hn, measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hn,
    lintegral_eq_lintegral_meas_lt _ hn measurable_id.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (augmented_tail_integrable g hm).lintegral_lt_top
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change slot M g m (Ioi x) ≤ ENNReal.ofReal ((augmented g m).real (Ioi x))
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) measureReal_nonneg]
  change (slot M g m).real (Ioi x) ≤ _
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    slot_cdf M g hm (le_of_lt hx), compl_Iic, neg_div]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine le_trans ?_ (div_le_self measureReal_nonneg hm')
  linarith [Real.add_one_le_exp (-((augmented g m).real (Ioi x) / m))]

/-- The finite values are the anchored Bellman and expected maximum iterates. -/
theorem finite_values (g : RunningGame) {m : ℕ} (hm : 1 ≤ m) :
    M.secretary (finiteGame M g m) = M.U (slot M g m) g.a m ∧
    prophet (finiteGame M g m) = P (slot M g m) g.a m := by
  exact ⟨M.secretary_eq m g.price (slot_offer M g hm),
    M.prophet_eq m g.price (slot_offer M g hm)⟩

/-- At unit drift this is the upstream approximant, including at index zero. -/
theorem finiteGame_unit (g : RunningGame) (hd : g.d = 1) (m : ℕ) :
    finiteGame M g m = approximant M.maxLaw g.a g.Λ m := by
  unfold finiteGame slot augmented
  rw [hd]
  rfl

end RunningComparison
