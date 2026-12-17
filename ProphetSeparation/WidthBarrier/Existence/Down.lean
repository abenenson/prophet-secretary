module

public import ProphetSeparation.WidthBarrier.Existence.TiltDefs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing a fraction of the intensity

The benchmark derivative is the negative integral of the marginal
benchmark value over all marks. We compute it before excluding atoms.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier.Variation
open Real MeasureTheory Set Filter Topology

variable (o : Optimum)

private def fraction (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma frac_pos (n : ℕ) : 0 < fraction n := by unfold fraction; positivity

private lemma frac_le (n : ℕ) : fraction n ≤ 1 := by
  exact div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))

private lemma frac_small : Tendsto fraction atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def reduced (n : ℕ) : RunningGame where
  a := o.g.a
  d := o.g.d
  Λ := (1 - fraction n).toNNReal • o.g.Λ
  price := o.g.price
  drift := o.g.drift
  finite := by infer_instance
  positive := Measure.ae_smul_measure o.g.positive _
  moment := o.g.moment.smul_measure_nnreal

private lemma reduced_tail (n : ℕ) (z : ℝ) :
    (reduced o n).Λ.real (Ioi z) = (1 - fraction n) * o.g.Λ.real (Ioi z) := by
  simp [reduced, Measure.real, ENNReal.toReal_mul,
    Real.coe_toNNReal _ (sub_nonneg.mpr (frac_le n))]

private def down : Move o.g where
  game := reduced o
  step := fraction
  pos := frac_pos
  small := frac_small
  a := 0
  price := by simp [reduced]
  q := fun z ↦ o.g.d - streamGain o.g z
  cont := continuous_const.sub (gain_continuous _)
  gain := by
    intro n z _
    simp only [streamGain, reduced, integral_smul_nnreal_measure, NNReal.smul_def,
      Real.coe_toNNReal _ (sub_nonneg.mpr (frac_le n)), smul_eq_mul]
    ring
  C := 1
  size := by simp
  bound := by
    intro z hz
    rw [abs_of_nonpos (sub_nonpos.mpr (drift_le_gain o.g z))]
    linarith [gain_anti o.g hz, o.norm, o.g.drift]

private def intensity (z : ℝ) := o.g.Λ.real (Ioi z)

private lemma intensity_meas : Measurable (intensity o) :=
  Antitone.measurable (show Antitone (intensity o) from
    fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h))

private abbrev prices := volume.restrict (Ioc o.g.a o.cap)

-- The inequality z < c is strict in the intensity even for atomic marks.
private lemma marginal :
    (∫ c, priceGain o.g c ∂o.g.Λ) =
      ∫ z, intensity o z * exp (-intensity o z) ∂prices o := by
  let k := fun c z ↦ (Iio c).indicator (fun u ↦ exp (-intensity o u)) z
  have ik : Integrable (Function.uncurry k) (o.g.Λ.prod (prices o)) := by
    have hm : Measurable (Function.uncurry k) :=
      ((intensity_meas o).comp measurable_snd).neg.exp.indicator
        (measurableSet_lt measurable_snd measurable_fst)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, k, indicator, mem_Iio]
    split
    · rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)
    simp
  calc
    _ = ∫ c, ∫ z, k c z ∂prices o ∂o.g.Λ := by
      apply integral_congr_ae
      filter_upwards [o.above, o.marks_le] with c hc hcap
      have e : Ioc o.g.a o.cap ∩ Iio c = Ioo o.g.a c := by
        ext z
        simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        grind
      rw [priceGain, intervalIntegral.integral_of_le hc.le, integral_Ioc_eq_integral_Ioo,
        prices, setIntegral_indicator measurableSet_Iio, e]
      rfl
    _ = _ := by
      rw [integral_integral_swap ik]
      apply integral_congr_ae
      refine ae_of_all _ fun z ↦ ?_
      change (∫ c, (Ioi z).indicator (fun _ ↦ exp (-intensity o z)) c ∂o.g.Λ) = _
      rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul]
      rfl

private def delta (p t : ℝ) := (exp (-p) - exp (-((1-t)*p))) / t

private lemma delta_lim (p : ℝ) :
    Tendsto (fun n ↦ delta p (fraction n)) atTop (𝓝 (-(p * exp (-p)))) := by
  have hd : HasDerivAt (fun t : ℝ ↦ -exp (-((1-t)*p))) (-(p * exp (-p))) 0 := by
    convert (((((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const p).neg).exp).neg using 1
    simp
    ring
  have ht : Tendsto fraction atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨frac_small, .of_forall frac_pos⟩
  apply (hd.tendsto_slope_zero_right.comp ht).congr'
  refine .of_forall fun n ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, zero_add, sub_zero, one_mul, delta]
  ring

private lemma delta_bound {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) (ht' : t ≤ 1) :
    ‖delta p t‖ ≤ p := by
  have e := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr ht') hp))
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(t*p)))
    (exp_pos (-((1-t)*p))).le
  rw [← exp_add, show -((1-t)*p) + -(t*p) = -p by ring] at h
  have h' := mul_le_mul_of_nonneg_right e (mul_nonneg ht.le hp)
  rw [delta, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht, abs_of_nonpos]
  · linarith
  exact sub_nonpos.mpr (exp_le_exp.mpr (by nlinarith))

private lemma change_eq (n : ℕ) :
    ((reduced o n).benchmark - o.g.benchmark) / fraction n =
      ∫ z, delta (intensity o z) (fraction n) ∂prices o := by
  have hi := (reduced o n).benchmark_integrable
  rw [show (reduced o n).a = o.g.a from rfl] at hi
  unfold RunningGame.benchmark
  rw [show (reduced o n).a = o.g.a from rfl, show (reduced o n).d = o.g.d from rfl,
    add_sub_add_left_eq_sub, ← integral_sub hi o.g.benchmark_integrable, ← integral_div]
  simp_rw [reduced_tail, sub_sub_sub_cancel_left]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self ?_
  intro z hz
  have hu : o.cap < z := lt_of_not_ge fun h ↦ hz.2 ⟨hz.1,h⟩
  have h0 : o.g.Λ (Ioi z) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (o.marks_le.mono fun _ h ↦ not_lt.mpr (h.trans hu.le))
  simp [Measure.real,h0]

/-- Proportionally remove marks, keeping prices and the running reward fixed. -/
theorem down_move (o : Optimum) :
    ∃ m : Move o.g, m.a = 0 ∧ m.q = (fun z ↦ o.g.d - streamGain o.g z) ∧
      m.benchLim (-(∫ c, priceGain o.g c ∂o.g.Λ)) := by
  refine ⟨down o, rfl, rfl, ?_⟩
  change Tendsto (fun n ↦ ((reduced o n).benchmark - o.g.benchmark) / fraction n) _ _
  simp_rw [change_eq, marginal, ← integral_neg]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ o.g.rate) (fun n ↦ ?_)
    (integrable_const _) (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ delta_lim _)
  · have hm := intensity_meas o
    unfold delta
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  exact (delta_bound (show 0 ≤ intensity o z from measureReal_nonneg) (frac_pos n)
    (frac_le n)).trans (measureReal_mono (subset_univ _))

end ProphetSeparation.WidthBarrier.Variation
