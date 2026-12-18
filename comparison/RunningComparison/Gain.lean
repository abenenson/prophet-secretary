module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import RunningComparison.Slots
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The gain from one Poisson slot

`gain_error` compares the scaled one-slot gain with the running gain uniformly
on bounded intervals of nonnegative prices. `step_nonexpansive` controls
propagation of errors in the finite recursion.
-/

@[expose] public noncomputable section
namespace RunningComparison
open MeasureTheory Set Filter
open scoped ENNReal Topology
open ProphetSeparation (RunningGame)
open ProphetSeparation.WidthBarrier (streamGain)
variable (M : FiniteIdentities)

/-- The expected gain over a continuation price, scaled by the number of slots. -/
def slotGain (g : RunningGame) (m : ℕ) (z : ℝ) : ℝ :=
  (m : ℝ) * (step (slot M g m) z - z)

include M in
/-- A single Bellman step cannot increase a continuation-price difference. -/
theorem step_nonexpansive {μ : Law} (hμ : Offer μ) (x y : ℝ) :
    |step μ x - step μ y| ≤ |x-y| := by
  let := hμ.1
  have hi := M.step_integrable hμ
  unfold step
  rw [← integral_sub (hi x) (hi y), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono ((hi x).sub (hi y)).norm (integrable_const |x-y|)
    (show (fun t ↦ ‖max t x - max t y‖) ≤ fun _ ↦ |x-y| from fun t ↦ by
      dsimp only
      rw [Real.norm_eq_abs, max_comm t x, max_comm t y]
      exact abs_max_sub_max_le_abs x y t)

include M in
private theorem step_tail {μ : Law} (hμ : Offer μ) (z : ℝ) :
    step μ z - z = ∫ x in Ioi z, μ.real (Ioi x) := by
  let := hμ.1
  have hi := (M.step_integrable hμ z).sub (integrable_const z)
  have hn : 0 ≤ᵐ[μ] (fun t ↦ max t z - z) :=
    ae_of_all _ fun t ↦ sub_nonneg.mpr (le_max_right _ _)
  rw [ProphetSeparation.WidthBarrier.shift_tail]
  have he := hi.integral_eq_integral_meas_lt hn
  simp only [Pi.sub_apply] at he
  rw [integral_sub (M.step_integrable hμ z) (integrable_const z),
    integral_const, probReal_univ, one_smul] at he
  refine he.trans (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro t ht
  apply congrArg (Measure.real μ)
  ext x
  change t < max x z - z ↔ z + t < x
  rw [lt_sub_iff_add_lt, lt_max_iff, or_iff_left (by linarith [mem_Ioi.mp ht]), add_comm]

private theorem exp_remainder {u : ℝ} (hu : 0 ≤ u) :
    u - (1 - Real.exp (-u)) ∈ Icc 0 (u ^ 2 / 2) := by
  refine ⟨by linarith [Real.add_one_le_exp (-u)], ?_⟩
  have hh : 0 ≤ 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have he : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hu) hh)
    nlinarith [sq_nonneg (u ^ 2)]
  linarith

private theorem scaled_remainder {L t n : ℝ} (ht : t ∈ Icc 0 L) (hn : 0 < n) :
    t - n * (1 - Real.exp (-t / n)) ∈ Icc 0 (L / (2*n) * t) := by
  obtain ⟨h₁, h₂⟩ := exp_remainder (div_nonneg ht.1 hn.le)
  rw [neg_div]
  constructor
  · convert mul_nonneg hn.le h₁ using 1
    field_simp
  · have hu := mul_le_mul_of_nonneg_left h₂ hn.le
    calc
      _ = n * (t / n - (1 - Real.exp (-(t / n)))) := by field_simp
      _ ≤ _ := hu
      _ ≤ _ := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right ht.2 ht.1]

private theorem augmented_excess (g : RunningGame) {m : ℕ} (hm : 1 ≤ m)
    {A z : ℝ} (hz : z ∈ Icc 0 A) :
    streamGain g z - (∫ x in Ioi z, (augmented g m).real (Ioi x)) ∈
      Icc 0 (g.d * A / height m) := by
  have hH : 0 < height m := by unfold height; positivity
  have hi : Integrable id (Measure.dirac (height m)) := integrable_dirac (by finiteness)
  let G : RunningGame := { g with
    Λ := augmented g m
    finite := augmented_finite g m
    positive := ae_add_measure_iff.mpr ⟨g.positive, Measure.ae_smul_measure (by simpa using hH) _⟩
    moment := g.moment.add_measure (hi.smul_measure ENNReal.ofReal_ne_top) }
  have he : (∫ x in Ioi z, (augmented g m).real (Ioi x)) =
      ∫ c, max (c-z) 0 ∂augmented g m := ProphetSeparation.WidthBarrier.tail_excess G z
  have hj : Integrable (fun c ↦ max (c-z) 0) (Measure.dirac (height m)) :=
    integrable_dirac (by finiteness)
  rw [he, augmented, marks,
    integral_add_measure (ProphetSeparation.WidthBarrier.stream_excess_integrable g z)
      (hj.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (div_nonneg g.drift hH.le), streamGain]
  have hl := mul_le_mul_of_nonneg_left (show max (height m - z) 0 ≤ height m from
    max_le (sub_le_self _ hz.1) hH.le) (div_nonneg g.drift hH.le)
  have hu := mul_le_mul_of_nonneg_left
    ((sub_le_sub_left hz.2 (height m)).trans (le_max_left _ 0)) (div_nonneg g.drift hH.le)
  rw [mul_sub] at hu
  rw [div_mul_cancel₀ _ hH.ne'] at hu hl
  rw [← mul_div_right_comm] at hu
  constructor <;> linarith

include M in
private theorem tail_cap (g : RunningGame) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (augmented g m).real (Ioi x) ∈ Icc 0 (g.rate + g.d) := by
  have hH : 1 ≤ height m :=
    Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
  let := augmented_finite g m
  refine ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans ?_⟩
  let hp : IsFiniteMeasure (marks g.d (height m)) :=
    (Measure.dirac _).smul_finite ENNReal.ofReal_ne_top
  rw [augmented, measureReal_add_apply, M.marks_total g.drift
    (zero_lt_one.trans_le hH)]
  exact add_le_add_right (div_le_self g.drift hH) _

/-- The scaled gain loses at most the sum of a prize truncation term and
a Poisson collision term, uniformly for prices in the stated interval. -/
theorem gain_error (g : RunningGame) {m : ℕ} (hm : 1 ≤ m)
    {A z : ℝ} (hz : z ∈ Icc 0 A) :
    streamGain g z - slotGain M g m z ∈
      Icc 0 (g.d * A / height m +
        (g.rate + g.d) * (g.d + g.firstMoment) / (2 * (m : ℝ))) := by
  have hμ := slot_offer M g hm
  let := hμ.1
  let f (x : ℝ) := (augmented g m).real (Ioi x)
  let q (x : ℝ) := (m : ℝ) * (slot M g m).real (Ioi x)
  let c := (g.rate + g.d) / (2 * (m : ℝ))
  have hf : IntegrableOn f (Ioi z) :=
    (augmented_tail_integrable g hm).mono_set (Ioi_subset_Ioi hz.1)
  have herr : ∀ᵐ x ∂volume.restrict (Ioi z), f x - q x ∈ Icc 0 (c * f x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold q
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      slot_cdf M g hm (hz.1.trans (mem_Ioi.mp hx).le)]
    exact scaled_remainder (tail_cap M g hm x) (by positivity)
  have hq : IntegrableOn q (Ioi z) := by
    have hmeas : Measurable fun x ↦ (slot M g m).real (Ioi x) :=
      Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
    refine Integrable.mono' hf (hmeas.const_mul _).aestronglyMeasurable ?_
    filter_upwards [herr] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)]
    exact sub_nonneg.mp hx.1
  have hi : (∫ x in Ioi z, f x) - slotGain M g m z ∈
      Icc 0 (c * ∫ x in Ioi z, f x) := by
    rw [slotGain, step_tail M hμ, ← integral_const_mul, ← integral_const_mul]
    change (∫ x in Ioi z, f x) - (∫ x in Ioi z, q x) ∈ _
    rw [← integral_sub hf hq]
    exact ⟨integral_nonneg_of_ae (herr.mono fun _ h ↦ h.1),
      integral_mono_ae (hf.sub hq) (hf.const_mul c) (herr.mono fun _ h ↦ h.2)⟩
  obtain ⟨hl, hu⟩ := augmented_excess g hm hz
  have hmass : (∫ x in Ioi z, f x) ≤ g.d + g.firstMoment := by
    rw [← ProphetSeparation.WidthBarrier.gain_zero]
    exact (sub_nonneg.mp hl).trans (ProphetSeparation.WidthBarrier.gain_anti g hz.1)
  have hc : 0 ≤ c := div_nonneg (add_nonneg measureReal_nonneg g.drift) (by positivity)
  have hbound := hi.2.trans (mul_le_mul_of_nonneg_left hmass hc)
  dsimp only [c] at hbound
  rw [div_mul_eq_mul_div] at hbound
  change 0 ≤ streamGain g z - (∫ x in Ioi z, f x) at hl
  change streamGain g z - (∫ x in Ioi z, f x) ≤ _ at hu
  constructor <;> linarith only [hl, hu, hi.1, hbound]

end RunningComparison
