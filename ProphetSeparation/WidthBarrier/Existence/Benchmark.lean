module

public import ProphetSeparation.WidthBarrier.Existence.Box
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of the expected maximum

Only atoms of the limiting law and the limiting sure price must be excluded
from pointwise convergence of the tail integrals.
`benchmark_cont` gives continuity on the entire parameter space.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real
namespace Capped
open Filter Topology

variable (M : ℝ) (p : Box)

/-- Tail probability above the sure price, extended by zero below it. -/
def integrand := (Ioi (decode M p).a).indicator (streamTail (decode M p))

theorem integrand_meas : Measurable (integrand M p) := by
  have ht : Measurable (fun z ↦ (decode M p).Λ.real (Ioi z)) :=
    Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  exact (measurable_const.sub ht.neg.exp).indicator measurableSet_Ioi

theorem below_one (z : ℝ) : ‖integrand M p z‖ ≤ 1 := by
  by_cases h : (decode M p).a < z
  · rw [integrand, indicator_of_mem h, streamTail, Real.norm_of_nonneg
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)))]
    exact sub_le_self _ (exp_pos _).le
  rw [integrand, indicator_of_notMem h, norm_zero]
  exact zero_le_one

theorem benchmark_eq : (decode M p).benchmark =
    p.2.1.val + p.1.val + ∫ z in Ioc (0:ℝ) 1, integrand M p z := by
  have ha : (decode M p).a ≤ 1 := p.1.property.2
  have h0 := (decode M p).price
  rw [benchmark_bounded _ ha (marks M p), integrand, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi (decode M p).a ∩ Ioc (0:ℝ) 1 = Ioc (decode M p).a 1 := by
    ext x
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,h0.trans_lt h.1,h.2⟩⟩
  rw [he]
  rfl

theorem tails_eq {z : ℝ} (hz : 0 ≤ z) :
    (decode M p).Λ.real (Ioi z) = (ENNReal.ofReal M).toReal * (law p : Measure ℝ).real (Ioi z) := by
  simp only [decode, Measure.restrict_apply measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi hz), raw, Measure.real,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul]

theorem tail_cont {z : ℝ} (hz : 0 ≤ z) (hm : (law p : Measure ℝ) {z} = 0) :
    Tendsto (fun q ↦ streamTail (decode M q) z) (𝓝 p) (𝓝 (streamTail (decode M p) z)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (law_continuous.tendsto p) (E := Ioi z) (by rw [frontier_Ioi, hm])
  simp_rw [streamTail, fun q ↦ tails_eq M q hz]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
    (ENNReal.tendsto_toReal (measure_ne_top _ _) |>.comp h)).neg.rexp

theorem integrand_cont {z : ℝ} (hz : 0 ≤ z) (hm : (law p : Measure ℝ) {z} = 0)
    (ha : z ≠ (decode M p).a) :
    Tendsto (fun q ↦ integrand M q z) (𝓝 p) (𝓝 (integrand M p z)) := by
  have hc : Continuous fun q : Box ↦ (decode M q).a :=
    continuous_subtype_val.comp continuous_fst
  rcases ha.lt_or_gt with hl | hl
  · rw [integrand, indicator_of_notMem hl.not_gt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hc.tendsto p).eventually (Ioi_mem_nhds hl)] with q hq
    exact (indicator_of_notMem (not_lt.mpr (le_of_lt hq)) _).symm
  rw [integrand, indicator_of_mem hl]
  refine (tail_cont M p hz hm).congr' ?_
  filter_upwards [(hc.tendsto p).eventually (Iio_mem_nhds hl)] with q hq
  exact (indicator_of_mem hq _).symm

/-- The benchmark is continuous even at laws with atoms. -/
theorem benchmark_cont : Continuous fun q ↦ (decode M q).benchmark := by
  simp_rw [benchmark_eq]
  refine ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).add
    (continuous_subtype_val.comp continuous_fst)).add ?_
  rw [continuous_iff_continuousAt]
  intro r
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1:ℝ))
    (Eventually.of_forall fun q ↦ (integrand_meas M q).aestronglyMeasurable)
    (Eventually.of_forall fun q ↦ ae_of_all _ (below_one M q)) (integrable_const _)
  have hn : {z : ℝ | 0 < (law r : Measure ℝ) {z}}.Countable :=
    Measure.countable_meas_level_set_pos (μ := (law r : Measure ℝ)) measurable_id
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hn.ae_notMem _,
    (countable_singleton (decode M r).a).ae_notMem _] with z hz hm ha
  exact integrand_cont M r hz.1.le (nonpos_iff_eq_zero.mp (not_lt.mp hm)) ha

end Capped
end ProphetSeparation.WidthBarrier
