module

public import ProphetSeparation.WidthBarrier.Existence.TiltDefs
import Mathlib.Tactic.Linarith

/-!
# Adding a single stream mark

The move in `add_move` inserts a point mass at the tested mark. Its exact
benchmark increment is the probability of at least one insertion times
the marginal benchmark value.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier.Variation

open Real MeasureTheory Set Filter Topology

namespace Insertion

variable (g : RunningGame) {c : ℝ} (hc : 0 < c)

private def insertMark (u : ℝ) : RunningGame := by
  let := (Measure.dirac c).smul_finite (ENNReal.ofReal_ne_top (r := u))
  refine { g with
    Λ := g.Λ + ENNReal.ofReal u • Measure.dirac c
    finite := by infer_instance
    positive := ae_add_measure_iff.mpr ⟨g.positive, Measure.ae_smul_measure ?_ _⟩
    moment := g.moment.add_measure ((integrable_dirac ?_).smul_measure ENNReal.ofReal_ne_top) }
  · simpa using hc
  · finiteness

private lemma gain_eq (z : ℝ) {u : ℝ} (hu : 0 < u) :
    streamGain (insertMark g hc u) z = streamGain g z + u * max (c-z) 0 := by
  have hi : Integrable (fun x ↦ max (x-z) 0) (Measure.dirac c) :=
    integrable_dirac (by finiteness)
  unfold streamGain insertMark
  dsimp only
  rw [integral_add_measure (stream_excess_integrable g z) (hi.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hu.le, smul_eq_mul, add_assoc]

private lemma tail_eq (z : ℝ) {u : ℝ} (hu : 0 < u) :
    (insertMark g hc u).Λ.real (Ioi z) =
      g.Λ.real (Ioi z) + if z < c then u else 0 := by
  let := (Measure.dirac c).smul_finite (ENNReal.ofReal_ne_top (r := u))
  unfold insertMark
  dsimp only
  rw [measureReal_add_apply, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hu.le]
  by_cases h : z < c <;> simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ioi,
    indicator, h]

private lemma benchmark_eq (hle : g.a ≤ c) {u : ℝ} (hu : 0 < u) :
    (insertMark g hc u).benchmark - g.benchmark = (1 - exp (-u)) * priceGain g c := by
  let f := insertMark g hc u
  have hi : IntegrableOn (fun z ↦ 1 - exp (-f.Λ.real (Ioi z))) (Ioi g.a) :=
    f.benchmark_integrable
  change (g.d + g.a + (∫ z in Ioi g.a, 1 - exp (-f.Λ.real (Ioi z)))) -
    (g.d + g.a + (∫ z in Ioi g.a, 1 - exp (-g.Λ.real (Ioi z)))) = _
  rw [add_sub_add_left_eq_sub, ← integral_sub hi g.benchmark_integrable,
    priceGain, intervalIntegral.integral_of_le hle, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    ← integral_const_mul, ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  apply integral_congr_ae
  refine ae_of_all _ fun z ↦ ?_
  change 1 - exp (-(insertMark g hc u).Λ.real (Ioi z)) - (1 - exp (-g.Λ.real (Ioi z))) = _
  rw [tail_eq g hc z hu]
  by_cases h : z < c
  · simp only [h, indicator_of_mem (mem_Iio.mpr h), ↓reduceIte, neg_add, Real.exp_add]
    ring
  simp [indicator, h]

private def step (n : ℕ) : ℝ := 1/((n:ℝ) + 1)

private lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private lemma step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma factor_limit :
    Tendsto (fun n ↦ (1 - exp (-step n)) / step n) atTop (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - exp (-t)) 1 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).neg.exp).const_sub 1)
  have ht : Tendsto step atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_zero, Eventually.of_forall fun n ↦ (step_pos n).ne'⟩
  simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht

private def pointMove : Move g := by
  refine {
    game := fun n ↦ insertMark g hc (step n)
    step := step
    pos := step_pos
    small := step_zero
    a := 0
    price := fun _ ↦ by simp [insertMark]
    q := fun z ↦ max (c-z) 0
    cont := by fun_prop
    gain := fun n z _ ↦ gain_eq g hc z (step_pos n)
    C := c
    size := by simpa using hc.le
    bound := ?_ }
  intro z hz
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ hz) hc.le

private lemma bench_lim (hle : g.a ≤ c) : (pointMove g hc).benchLim (priceGain g c) := by
  have ht := factor_limit.mul_const (priceGain g c)
  rw [one_mul] at ht
  refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
  change _ = ((insertMark g hc (step n)).benchmark - g.benchmark) / step n
  rw [benchmark_eq g hc hle (step_pos n), div_mul_eq_mul_div]

end Insertion

/-- Perturb an optimum by adding a vanishing intensity at or above the sure price. -/
theorem add_move (o : Optimum) {c : ℝ} (hc : o.g.a ≤ c) (hc' : 0 < c) :
    ∃ m : Move o.g, m.a = 0 ∧ m.q = (fun z ↦ max (c-z) 0) ∧ m.benchLim (priceGain o.g c) := by
  exact ⟨Insertion.pointMove o.g hc', rfl, rfl, Insertion.bench_lim o.g hc' hc⟩

end ProphetSeparation.WidthBarrier.Variation
