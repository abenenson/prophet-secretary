module

public import ProphetSeparation.WidthBarrier.Existence.Clip
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncation and deletion of marks

The old paths are exact solutions after sending the expected excess to drift.
`clipped_online` and `clipped_benchmark` control clipping. `trimmed_benchmark`
justifies deleting marks that cannot improve on the sure offer.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real
variable (g : RunningGame)

theorem shift_tail (f : ℝ → ℝ) (z : ℝ) :
    (∫ c in Ioi z, f c) = ∫ x in Ioi (0:ℝ), f (z+x) := by
  rw [← (measurePreserving_add_left volume z).setIntegral_preimage_emb
    (measurableEmbedding_addLeft z)]
  have he : (fun x ↦ z+x) ⁻¹' Ioi z = Ioi 0 := by ext; simp
  rw [he]

theorem tail_excess (z : ℝ) :
    (∫ x in Ioi z, g.Λ.real (Ioi x)) = ∫ c, max (c-z) 0 ∂g.Λ := by
  rw [shift_tail, (stream_excess_integrable g z).integral_eq_integral_meas_lt
    (ae_of_all _ (fun _ ↦ le_max_right _ _))]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  apply congrArg (Measure.real g.Λ)
  ext c
  simp only [mem_Ioi, mem_ofPred_eq, lt_max_iff, not_lt.mpr ht.le, or_false]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem tail_mass_integrable : IntegrableOn (fun x ↦ g.Λ.real (Ioi x)) (Ioi 0) := by
  have hm : Measurable fun t ↦ g.Λ.real (Ioi t) :=
    Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  refine ⟨hm.aestronglyMeasurable,?_⟩
  have he := lintegral_eq_lintegral_meas_lt g.Λ
    (show 0 ≤ᵐ[g.Λ] (id : ℝ → ℝ) from g.positive.mono fun _ h ↦ h.le)
    measurable_id.aemeasurable
  have hf := g.moment.lintegral_lt_top
  rw [he] at hf
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ measureReal_nonneg)]
  simpa [Measure.real, Ioi, id_eq] using hf

theorem tail_le_excess {z : ℝ} (hz : 0 ≤ z) :
    (∫ x in Ioi z, streamTail g x) ≤ ∫ c, max (c-z) 0 ∂g.Λ := by
  rw [← tail_excess]
  refine integral_mono ((streamBench_integrable g).mono_set (Ioi_subset_Ioi hz))
    ((tail_mass_integrable g).mono_set (Ioi_subset_Ioi hz)) ?_
  intro x
  change 1 - exp (-(g.Λ.real (Ioi x))) ≤ g.Λ.real (Ioi x)
  linarith [Real.add_one_le_exp (-(g.Λ.real (Ioi x)))]

/-- Replace marks above one by one and send their excess to drift. -/
def clipped : RunningGame where
  a := g.a
  d := streamGain g 1
  Λ := g.Λ.map (fun c ↦ min c 1)
  price := g.price
  drift := g.drift.trans (drift_le_gain _ _)
  finite := by infer_instance
  positive := (ae_map_iff (measurable_id'.min measurable_const).aemeasurable
    measurableSet_Ioi).mpr (g.positive.mono fun _ hc ↦ lt_min hc zero_lt_one)
  moment := (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_id'.min measurable_const).aemeasurable).mpr (g.moment.inf (integrable_const 1))

theorem clipped_marks : ∀ᵐ c ∂(clipped g).Λ, c ≤ 1 :=
  (ae_map_iff (measurable_id'.min measurable_const).aemeasurable measurableSet_Iic).mpr
    (ae_of_all _ fun _ ↦ min_le_right _ _)

theorem clipped_rate : (clipped g).rate = g.rate := by
  simp only [RunningGame.rate, Measure.real, clipped]
  rw [Measure.map_apply (measurable_id'.min measurable_const) MeasurableSet.univ, preimage_univ]

/-- Clipping preserves the gain up to the clipping level. -/
theorem clipped_gain {z : ℝ} (hz : z ≤ 1) : streamGain (clipped g) z = streamGain g z := by
  have hi : Integrable (fun c ↦ max (min c 1-z) 0) g.Λ :=
    ((g.moment.inf (integrable_const 1)).sub (integrable_const z)).sup (integrable_const 0)
  simp only [clipped, streamGain]
  rw [integral_map (measurable_id'.min measurable_const).aemeasurable
    (show Measurable (fun c : ℝ ↦ max (c-z) 0) from
      (measurable_id'.sub measurable_const).sup measurable_const).aestronglyMeasurable,
    add_assoc, ← integral_add (stream_excess_integrable g 1) hi]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  dsimp only
  rcases le_total c 1 with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), zero_add]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr hz),
      max_eq_left (sub_nonneg.mpr (hz.trans h))]
    ring

/-- At online value one both trajectories stay in the region of unchanged gain. -/
theorem clipped_online (h : g.online = 1) : (clipped g).online = 1 := by
  have he := (compare_paths (clipped g) g.X_zero (by simp [RunningGame.Y] : g.Y 0 = g.a)
    (fun _ ht ↦ X_gain_deriv g ht) (fun _ ht ↦ weighted_product_deriv g ht)
    (le_refl 0) (by simp [clipped])
    (fun _ ht ↦ by rw [clipped_gain g ((X_le_online g ht).trans_eq h)]; simp)
    (fun _ ht ↦ by rw [clipped_gain g ((Y_le_online g ht).trans_eq h)]; simp)
    (right_mem_Icc.mpr zero_le_one)).2
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at he
  exact he.trans h

/-- Moving the excess to drift can only increase the benchmark. -/
theorem clipped_benchmark (ha : g.a ≤ 1) : g.benchmark ≤ (clipped g).benchmark := by
  have he : (∫ z in Ioc g.a 1, streamTail (clipped g) z) =
      ∫ z in Ioc g.a 1, streamTail g z := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    simp only [streamTail, clipped, Measure.real]
    rw [Measure.map_apply (measurable_id'.min measurable_const) measurableSet_Ioi]
    have hp : (fun c ↦ min c 1) ⁻¹' Ioi z = Ioi z := by ext; simp [hz.2]
    rw [hp]
  rw [benchmark_bounded (clipped g) ha (clipped_marks g)]
  change g.d + g.a + (∫ z in Ioi g.a, streamTail g z) ≤
    streamGain g 1 + g.a + ∫ z in Ioc g.a 1, streamTail (clipped g) z
  rw [he, bench_split g g.price ha, streamGain]
  linarith [tail_le_excess g zero_le_one]

/-- Drop the marks that never improve on the sure offer in the benchmark. -/
def trimmed : RunningGame where
  a := g.a
  d := g.d
  Λ := g.Λ.restrict (Ioi g.a)
  price := g.price
  drift := g.drift
  finite := by infer_instance
  positive := ae_restrict_of_ae g.positive
  moment := g.moment.restrict

theorem trimmed_rate : (trimmed g).rate ≤ g.rate :=
  ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self univ)

theorem trimmed_online : (trimmed g).online ≤ g.online := by
  apply (trajectories_mono (trimmed g) g le_rfl _ (right_mem_Icc.mpr zero_le_one)).2
  intro z _
  apply add_le_add le_rfl
  exact setIntegral_le_integral (stream_excess_integrable g z) (ae_of_all _ fun _ ↦ le_max_right _ _)

theorem trimmed_benchmark : (trimmed g).benchmark = g.benchmark := by
  unfold RunningGame.benchmark
  apply congrArg ((g.d + g.a) + ·)
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  change g.a < z at hz
  simp only [trimmed, measureReal_restrict_apply measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi hz.le)]

end ProphetSeparation.WidthBarrier
