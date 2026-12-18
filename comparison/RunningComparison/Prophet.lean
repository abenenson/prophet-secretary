module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import RunningComparison.Slots
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-!
# The prophet benchmark along the slot approximation

`finite_prophet` computes the finite benchmark by its open tail above the sure price.
Under `FiniteIdentities`, `prophet_limit` recovers the running benchmark without
a limiting pair or infimum comparison.
-/

noncomputable section
namespace RunningComparison

open MeasureTheory Set Filter
open scoped ENNReal Topology
open ProphetSeparation (RunningGame)
open ProphetSeparation.WidthBarrier (shift_tail)
variable (M : FiniteIdentities)

private theorem excess_event {a t : ℝ} (ht : 0 < t) (m : ℕ) :
    {x : Fin m → ℝ | t < top a x - a} =
      (univ.pi fun _ : Fin m ↦ Iic (a + t))ᶜ := by
  ext x
  have h : top a x ≤ a + t ↔ ∀ i, x i ≤ a + t := by
    rw [top, csSup_le_iff ((finite_range x).insert _).bddAbove (insert_nonempty _ _)]
    simp [ht.le]
  simp only [mem_ofPred_eq, mem_compl_iff, Set.mem_pi, mem_univ, mem_Iic, forall_const]
  rw [lt_sub_iff_add_lt, add_comm t, ← h, not_le]

/-- The sure price plus the open tail integral of the augmented Poisson maximum is
the finite prophet's value. Inclusive slot CDFs account for ties at every price. -/
public theorem finite_prophet (g : RunningGame) {m : ℕ} (hm : 1 ≤ m) :
    prophet (finiteGame M g m) =
      g.a + ∫ x in Ioi g.a, 1 - Real.exp (-((augmented g m).real (Ioi x))) := by
  let X : Family m := fun _ ↦ slot M g m
  let : IsProbabilityMeasure (slot M g m) := (slot_offer M g hm).1
  let : IsProbabilityMeasure (Measure.pi X) := by unfold X; infer_instance
  have hi := M.top_integrable (X := X) (fun _ ↦ slot_offer M g hm) g.a
  have he : Integrable (fun x ↦ top g.a x - g.a) (Measure.pi X) :=
    hi.sub (integrable_const _)
  have hn : 0 ≤ᵐ[Measure.pi X] (fun x ↦ top g.a x - g.a) := by
    refine ae_of_all _ fun x ↦ sub_nonneg.mpr ?_
    exact le_csSup ((finite_range x).insert _).bddAbove (mem_insert _ _)
  rw [(finite_values M g hm).2, P, add_comm g.a, ← sub_eq_iff_eq_add]
  change (∫ x, top g.a x ∂Measure.pi X) - g.a = _
  have hc : (∫ _x, g.a ∂Measure.pi X) = g.a := by simp
  have hs := integral_sub hi (integrable_const g.a)
  rw [hc] at hs
  rw [← hs, he.integral_eq_integral_meas_lt hn, shift_tail _ g.a]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hmeas : MeasurableSet (univ.pi fun _ : Fin m ↦ Iic (g.a + t)) :=
    MeasurableSet.pi (to_countable _) (fun _ _ ↦ measurableSet_Iic)
  rw [excess_event ht, measureReal_compl hmeas, probReal_univ, measureReal_def, Measure.pi_pi]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [X, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [← measureReal_def, slot_cdf M g hm (add_nonneg g.price (le_of_lt ht)),
    ← Real.exp_nat_mul, mul_div_cancel₀ _ hm']

private def tail (g : RunningGame) (x : ℝ) := 1 - Real.exp (-g.Λ.real (Ioi x))

private def chance (g : RunningGame) (m : ℕ) := 1 - Real.exp (-(g.d / height m))

-- A prize only changes the tail below its height. The indicator uses strict
-- inequality because the prize itself is an atom of the augmented measure.
private theorem prize_correction (g : RunningGame) {m : ℕ} (hm : 1 ≤ m)
    (ha : g.a ≤ height m) :
    prophet (finiteGame M g m) = g.a + (∫ x in Ioi g.a, tail g x) +
      chance g m * (height m - g.a - ∫ x in g.a..height m, tail g x) := by
  let H := height m
  let F := fun x ↦ 1 - tail g x
  have hH : 0 < H := by unfold H height; positivity
  have ht : IntegrableOn (tail g) (Ioi g.a) := g.benchmark_integrable
  have hi : IntegrableOn (tail g) (Ioo g.a H) := ht.mono_set Ioo_subset_Ioi_self
  have hc : IntegrableOn (fun _ ↦ (1 : ℝ)) (Ioo g.a H) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hf : IntegrableOn ((Iio H).indicator F) (Ioi g.a) := by
    rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet, Iio_inter_Ioi]
    exact hc.sub hi
  have split_tail : (fun x ↦ 1 - Real.exp (-((augmented g m).real (Ioi x)))) =
      fun x ↦ tail g x + chance g m * (Iio H).indicator F x := by
    funext x
    let := (Measure.dirac H).smul_finite (ENNReal.ofReal_ne_top (r := g.d / H))
    have mass : (augmented g m).real (Ioi x) =
        g.Λ.real (Ioi x) + if x < H then g.d / H else 0 := by
      change (g.Λ + ENNReal.ofReal (g.d / H) • Measure.dirac H).real (Ioi x) = _
      rw [measureReal_add_apply, measureReal_ennreal_smul_apply,
        ENNReal.toReal_ofReal (div_nonneg g.drift hH.le)]
      by_cases hx : x < H <;>
        simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ioi, indicator, hx]
    rw [mass]
    by_cases hx : x < H
    · simp only [ite_eq_left hx, neg_add, Real.exp_add, indicator_of_mem (mem_Iio.mpr hx),
        F, tail, chance, H]
      ring
    simp [hx, indicator, tail]
  rw [finite_prophet M g hm, split_tail, integral_add ht (hf.const_mul _),
    integral_const_mul, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, add_assoc,
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo]
  unfold F
  rw [integral_sub hc hi, setIntegral_const, Real.volume_real_Ioo_of_le ha, smul_eq_mul, mul_one]

include M in
private theorem price_limit (g : RunningGame) :
    Tendsto (fun m ↦ height m * chance g m) atTop (𝓝 g.d) := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(g.d * t))) g.d 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul g.d).neg.exp).const_sub 1)
  simpa [Function.comp_def, smul_eq_mul, chance, div_eq_mul_inv] using
    hd.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero.comp M.height_limit)

/-- Under `FiniteIdentities` the finite prophet values converge to the benchmark
for every running game, including zero drift and unbounded marks of finite first moment. -/
public theorem prophet_limit (g : RunningGame) :
    Tendsto (fun m ↦ prophet (finiteGame M g m)) atTop (𝓝 g.benchmark) := by
  have hq : Tendsto (chance g) atTop (𝓝 0) := by
    unfold chance
    simpa using (M.height_limit.const_div_atTop g.d).neg.rexp.const_sub 1
  have hi : IntegrableOn (tail g) (Ioi g.a) := g.benchmark_integrable
  have ht := intervalIntegral_tendsto_integral_Ioi g.a hi M.height_limit
  have h := ((price_limit M g).sub (hq.mul (ht.const_add g.a))).const_add
    (g.a + ∫ x in Ioi g.a, tail g x)
  rw [zero_mul, sub_zero, add_comm _ g.d, ← add_assoc] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1, M.height_limit.eventually (eventually_ge_atTop g.a)]
    with m hm ha
  rw [prize_correction M g hm ha]
  ring

end RunningComparison
