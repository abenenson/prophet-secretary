module

public import ProphetSeparation.WidthBarrier.Existence.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous dependence of the online value

Weak convergence gives pointwise control of the gains. A finite cover of
the original path range upgrades this to the error required by comparison.
`uniform_gain` controls a bounded interval of prices and `online_cont` follows.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real
namespace Capped
open Filter Topology

variable (M : ℝ) (p : Box)

/-- The excess above a fixed price as a continuous test on the mark interval. -/
def test (z : ℝ) : C(UnitPrice, ℝ) := ⟨fun c ↦ max ((c:ℝ)-z) 0, by fun_prop⟩

theorem gain_eq {z : ℝ} (hz : 0 ≤ z) :
    streamGain (decode M p) z =
      p.2.1.val + (ENNReal.ofReal M).toReal * ∫ c, test z c ∂p.2.2 := by
  have he : (Ioi (0:ℝ)).indicator (fun c ↦ max (c-z) 0) = fun c ↦ max (c-z) 0 := by
    ext c
    by_cases hc : 0 < c
    · rw [indicator_of_mem hc]
    rw [indicator_of_notMem hc, max_eq_right (sub_nonpos.mpr ((not_lt.mp hc).trans hz))]
  simp only [streamGain, decode]
  rw [← integral_indicator measurableSet_Ioi, he, raw, integral_smul_measure, smul_eq_mul,
    law, ProbabilityMeasure.toMeasure_map, integral_map measurable_subtype_coe.aemeasurable
      (show Measurable (fun c : ℝ ↦ max (c-z) 0) from
        (measurable_id'.sub measurable_const).sup measurable_const).aestronglyMeasurable]
  rfl

theorem gain_cont {z : ℝ} (hz : 0 ≤ z) :
    Continuous fun q ↦ streamGain (decode M q) z := by
  simp_rw [fun q ↦ gain_eq M q hz]
  exact (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).add
    (continuous_const.mul ((ProbabilityMeasure.continuous_integral_continuousMap (test z)).comp
      (continuous_snd.comp continuous_snd)))

theorem uniform_gain (hM : 0 ≤ M) (u : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ q in 𝓝 p, ∀ z ∈ Icc 0 u, |streamGain (decode M q) z - streamGain (decode M p) z| ≤ e := by
  have hm : 0 < 3*(M+1) := by positivity
  obtain ⟨s,hs,hf,hcov⟩ := finite_cover_balls_of_compact
    (isCompact_Icc (a := 0) (b := u)) (div_pos he hm)
  have hn : ∀ᶠ q in 𝓝 p, ∀ y ∈ s,
      dist (streamGain (decode M q) y) (streamGain (decode M p) y) < e/3 :=
    (eventually_all_finite hf).mpr fun y hy ↦ Metric.tendsto_nhds.mp
      ((gain_cont M (hs hy).1).tendsto p) _ (by positivity)
  filter_upwards [hn] with q hq
  intro z hz
  obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.mp (hcov hz)
  have hb := (lt_div_iff₀ hm).mp (Metric.mem_ball.mp hzy)
  rw [Real.dist_eq] at hb
  have h (r) : |streamGain (decode M r) z - streamGain (decode M r) y| ≤ e/3 := by
    refine (gain_lip _ _ _).trans ((mul_le_mul_of_nonneg_right (rate M r hM)
      (abs_nonneg _)).trans ?_)
    linarith [abs_nonneg (z-y)]
  specialize hq y hy
  rw [Real.dist_eq] at hq
  exact abs_sub_le_iff.mpr (by
    constructor <;> linarith [(abs_le.mp (h p)).1, (abs_le.mp (h p)).2,
      (abs_le.mp (h q)).1, (abs_le.mp (h q)).2, (abs_lt.mp hq).1, (abs_lt.mp hq).2])

/-- The online value varies continuously in the compact parameters. -/
theorem online_cont (hM : 0 ≤ M) : Continuous fun q ↦ (decode M q).online := by
  rw [continuous_iff_continuousAt]
  intro r
  apply Metric.tendsto_nhds.mpr
  intro e he
  let g := decode M r
  let u := g.a + 2*(g.d+g.firstMoment)
  have ha : Continuous fun q : Box ↦ (decode M q).a :=
    continuous_subtype_val.comp continuous_fst
  have he' : 0 < e/3 := by positivity
  filter_upwards [uniform_gain M r hM u he', Metric.tendsto_nhds.mp (ha.tendsto r) _ he']
    with q hq hprice
  rw [Real.dist_eq] at hprice ⊢
  have h := (compare_paths (decode M q) g.X_zero (by simp [RunningGame.Y] : g.Y 0 = g.a)
    (fun _ ht ↦ X_gain_deriv g ht) (fun _ ht ↦ weighted_product_deriv g ht)
    he'.le hprice.le
    (fun _ ht ↦ hq _ ⟨(g.X_bounds ht).1,(X_le_Y g ht).trans (g.Y_bounds ht).2⟩)
    (fun _ ht ↦ hq _ (g.Y_bounds ht)) (right_mem_Icc.mpr zero_le_one)).2
  exact h.trans_lt (by linarith)

end Capped
end ProphetSeparation.WidthBarrier
