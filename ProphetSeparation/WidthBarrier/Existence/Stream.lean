module

public import ProphetSeparation.WidthBarrier.Existence.Slopes
import ProphetSeparation.WidthBarrier.Existence.StreamClock
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Stream benchmark versus the online threshold

For `stream_bound`, compose the reciprocal clock with the ratio of a cumulative deficit to
the current gain. Right derivatives use the strict tail, including at atoms.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Real MeasureTheory Set Filter Topology
namespace Stream
variable (g : RunningGame)

private def tail (z : ℝ) := g.Λ.real (Ioi z)
private def reward (z : ℝ) := 1 - exp (-tail g z)

private lemma tail_meas : Measurable (tail g) :=
  Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)

private lemma tail_int : IntegrableOn (tail g) (Ioi 0) := by
  refine ⟨(tail_meas g).aestronglyMeasurable, ?_⟩
  have he := lintegral_eq_lintegral_meas_lt g.Λ
    (show 0 ≤ᵐ[g.Λ] (id : ℝ → ℝ) from g.positive.mono fun _ h ↦ h.le)
    measurable_id.aemeasurable
  have hf := g.moment.lintegral_lt_top
  rw [he] at hf
  unfold tail
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ measureReal_nonneg)]
  simpa [Measure.real, Ioi, id_eq] using hf

private lemma tail_right (z : ℝ) : ContinuousWithinAt (tail g) (Ici z) z := by
  have h := (show IntegrableOn (fun _ ↦ (1:ℝ)) (Ioi z) g.Λ from
    (integrable_const _).integrableOn).continuousWithinAt_Ici_primitive_Ioi
  unfold tail
  simpa [setIntegral_const] using h

private lemma gain_eq (z : ℝ) : streamGain g z = g.d + ∫ x in Ioi z, tail g x := by
  rw [streamGain, (stream_excess_integrable g z).integral_eq_integral_meas_lt
    (ae_of_all _ fun _ ↦ le_max_right _ _), ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi z).indicator (tail g)) z]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun t ↦ ?_
  dsimp only
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht),
      indicator_of_mem (mem_Ioi.mpr (by linarith : z < t+z))]
    unfold tail
    congr 1
    ext c
    simp only [mem_ofPred_eq, mem_Ioi, lt_max_iff, not_lt.mpr ht.le, or_false, lt_sub_iff_add_lt]
  rw [indicator_of_notMem (mt mem_Ioi.mp ht),
    indicator_of_notMem (show t+z ∉ Ioi z from not_lt.mpr (by linarith))]

private lemma bench_le {z : ℝ} (hz : 0 ≤ z) :
    streamBench g ≤ streamGain g z + ∫ x in (0:ℝ)..z, reward g x := by
  have h : IntegrableOn (reward g) (Ioi 0) := streamBench_integrable g
  have h' := h.mono_set (Ioi_subset_Ioi hz)
  have hm : (∫ x in Ioi z, reward g x) ≤ ∫ x in Ioi z, tail g x :=
    integral_mono h' ((tail_int g).mono_set (Ioi_subset_Ioi hz))
      (fun x ↦ by unfold reward; linarith [add_one_le_exp (-tail g x)])
  change g.d + (∫ x in Ioi 0, reward g x) ≤ _
  rw [← intervalIntegral.integral_interval_add_Ioi h h', gain_eq]
  linarith

private def cost (z : ℝ) := 344/1000 + exp (-tail g z)

private lemma cost_mono : Monotone (cost g) :=
  fun _ _ h ↦ add_le_add le_rfl (exp_le_exp.mpr (neg_le_neg
    (measureReal_mono (Ioi_subset_Ioi h))))

private lemma cost_pos (z : ℝ) : 0 < cost g z := by unfold cost; positivity

private def num (z : ℝ) := ∫ x in (0:ℝ)..z, cost g x

private lemma num_eq {z : ℝ} (hz : 0 ≤ z) :
    num g z = 1.344*z - ∫ x in (0:ℝ)..z, reward g x := by
  have h : IntegrableOn (reward g) (Ioi 0) := streamBench_integrable g
  have hr := (intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mpr
    (h.mono_set Ioc_subset_Ioi_self)
  have he : cost g = fun x ↦ 1.344 - reward g x := by
    ext x
    unfold cost reward
    ring
  rw [num, he, intervalIntegral.integral_sub intervalIntegrable_const hr,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm z]

private lemma num_mono {x y : ℝ} (h : x ≤ y) : num g x ≤ num g y := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((cost_mono g).intervalIntegrable (μ := volume) (a := 0) (b := x))
    ((cost_mono g).intervalIntegrable (b := y))
  unfold num
  rw [← he]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h (fun t _ ↦ (cost_pos g t).le))

private lemma num_deriv (z : ℝ) : HasDerivWithinAt (num g) (cost g z) (Ici z) z := by
  apply intervalIntegral.integral_hasDerivWithinAt_right
    (t := Ioi z) (cost_mono g).intervalIntegrable
    (cost_mono g).measurable.stronglyMeasurable.stronglyMeasurableAtFilter
  exact continuousWithinAt_const.add ((tail_right g z).mono Ioi_subset_Ici_self).neg.rexp

private lemma gain_deriv {z : ℝ} (hz : 0 ≤ z) :
    HasDerivWithinAt (streamGain g) (-tail g z) (Ici z) z := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mpr
    ((tail_int g).mono_set Ioc_subset_Ioi_self)
  have dh := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici z) hi
    (tail_meas g).stronglyMeasurable.stronglyMeasurableAtFilter
    ((tail_right g z).mono Ioi_subset_Ici_self)
  have he (x : ℝ) (hx : 0 ≤ x) :
      streamGain g x = streamGain g 0 - ∫ u in (0:ℝ)..x, tail g u := by
    rw [gain_eq, gain_eq, ← intervalIntegral.integral_Ioi_sub_Ioi (tail_int g) hx]
    ring
  exact (dh.const_sub (streamGain g 0)).congr (fun x hx ↦ he x (hz.trans hx)) (he z hz)

private def ratio (h : ℝ) := num g (g.X h) / streamGain g (g.X h)

private lemma ratio_zero : ratio g 0 = 0 := by simp [ratio, g.X_zero, num]

private lemma X_nn {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) : 0 ≤ g.X h := by
  simpa [g.X_zero] using g.X_mono (left_mem_Icc.mpr zero_le_one) hh hh.1

variable (hd : 0 < g.d)
include hd

private lemma ratio_mono : MonotoneOn (ratio g) (Icc 0 1) := by
  intro x hx y hy hxy
  have h := g.X_mono hx hy hxy
  have hn := num_mono g (X_nn g hy)
  rw [show num g 0 = 0 by simp [num]] at hn
  exact div_le_div₀ hn (num_mono g h) (hd.trans_le (drift_le_gain g _)) (gain_anti g h)

private lemma ratio_cont : ContinuousOn (ratio g) (Icc 0 1) := by
  have hx : ContinuousOn g.X (Icc 0 1) := fun _ hh ↦ (X_gain_deriv g hh).continuousWithinAt
  have hn : Continuous (num g) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ (cost_mono g).intervalIntegrable) 0
  exact (hn.comp_continuousOn hx).div ((gain_continuous g).comp_continuousOn hx)
    (fun x _ ↦ (hd.trans_le (drift_le_gain g _)).ne')

private lemma ratio_deriv {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (ratio g) (cost g (g.X h) + tail g (g.X h) * ratio g h) (Ioi h) h := by
  have hc := Ioo_subset_Icc_self hh
  have hx := (X_gain_deriv g hc).mono (Icc_subset_Icc hh.1.le le_rfl)
  have hm : MapsTo g.X (Icc h 1) (Ici (g.X h)) :=
    fun x hx ↦ g.X_mono hc ⟨hh.1.le.trans hx.1,hx.2⟩ hx.1
  have hp := hd.trans_le (drift_le_gain g (g.X h))
  have hn := (num_deriv g (g.X h)).comp h hx hm
  have hg := (gain_deriv g (X_nn g hc)).comp h hx hm
  have hr := hn.div hg hp.ne'
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin _
    (mem_of_superset (Ioc_mem_nhdsGT hh.2) Ioc_subset_Icc_self)
  convert hr using 1
  · rfl
  simp only [Function.comp_apply, ratio]
  field_simp
  ring

private lemma ratio_end : 1 ≤ ratio g 1 := by
  by_contra! ht
  have hr (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ratio g x ∈ Icc (0:ℝ) 1 := by
    have hm := ratio_mono g hd
    exact ⟨(ratio_zero g).symm.trans_le (hm (left_mem_Icc.mpr zero_le_one) hx hx.1),
      (hm hx (right_mem_Icc.mpr zero_le_one) hx.2).trans ht.le⟩
  obtain ⟨b, hb, hp, hi⟩ := stream_clock
  let B := IccExtend (zero_le_one' ℝ) ((Icc (0:ℝ) 1).domRestrict b)
  have hc : Continuous B :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hb)
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : B x = b x := IccExtend_of_mem _ _ hx
  let F := fun u ↦ ∫ x in (0:ℝ)..u, B x
  have hf : Continuous F := intervalIntegral.continuous_primitive (hc.intervalIntegrable) 0
  have hF (u : ℝ) : HasDerivAt F (B u) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hlow := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (φ := fun _ ↦ 1) zero_le_one (hf.comp_continuousOn (ratio_cont g hd))
    (fun x hx ↦ (hF _).comp_hasDerivWithinAt x (ratio_deriv g hd hx))
    (integrableOn_const (by simp)) (fun x hx ↦ by
      have h := hr x (Ioo_subset_Icc_self hx)
      rw [he _ h]
      exact (hp _ h).2 (tail g (g.X x)) measureReal_nonneg)
  have h₁ := hr 1 (right_mem_Icc.mpr zero_le_one)
  have hu : F (ratio g 1) ≤ ∫ x in (0:ℝ)..1, b x := by
    rw [show (∫ x in (0:ℝ)..1, b x) = ∫ x in (0:ℝ)..1, B x from
      intervalIntegral.integral_congr (fun x hx ↦ (he x (by simpa using hx)).symm)]
    refine intervalIntegral.integral_mono_interval le_rfl h₁.1 ht.le ?_
      (hc.intervalIntegrable 0 1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h := Ioc_subset_Icc_self hx
    simpa only [Pi.zero_apply, he _ h] using (hp x h).1
  have hz : F 0 = 0 := by simp [F]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
    Function.comp_apply, ratio_zero, hz] at hlow
  exact (hlow.trans hu).not_gt hi

end Stream

/-- The stream benchmark is at most 1.344 times the online value with positive drift. -/
theorem stream_bound (g : RunningGame) (hd : 0 < g.d) : streamBench g ≤ 1.344 * g.X 1 := by
  have hz := Stream.X_nn g (right_mem_Icc.mpr zero_le_one)
  have h := Stream.ratio_end g hd
  rw [Stream.ratio, le_div_iff₀ (hd.trans_le (drift_le_gain g _)), Stream.num_eq g hz] at h
  linarith [Stream.bench_le g hz]

end ProphetSeparation.WidthBarrier
