module

public import ProphetSeparation.WidthBarrier.Thresholds
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Gain form of the running equations

`X_gain_deriv` and `weighted_gain_deriv` express the two flows in terms of
the same decreasing gain function. Scalar comparison gives `X_le_Y`.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real

variable (g : RunningGame)

/-- Drift plus aggregate expected excess at price z. -/
def streamGain (z : ℝ) := g.d + ∫ c, max (c-z) 0 ∂g.Λ

/-- Full drift and the expected stream maximum without a sure offer. -/
def streamBench := g.d + ∫ z in Ioi (0:ℝ), 1 - exp (-(g.Λ.real (Ioi z)))

theorem streamBench_integrable :
    IntegrableOn (fun z ↦ 1 - exp (-(g.Λ.real (Ioi z)))) (Ioi (0:ℝ)) := by
  exact ({g with a := 0, price := le_rfl} : RunningGame).benchmark_integrable

theorem stream_excess_integrable (z : ℝ) : Integrable (fun c ↦ max (c-z) 0) g.Λ :=
  (g.moment.sub (integrable_const z)).sup (integrable_const _)

/-- The initial gain is drift plus the first moment of the marks. -/
theorem gain_zero : streamGain g 0 = g.d + g.firstMoment := by
  unfold streamGain RunningGame.firstMoment
  congr 1
  exact integral_congr_ae (g.positive.mono fun c hc ↦ by simp [hc.le])

theorem drift_le_gain (z : ℝ) : g.d ≤ streamGain g z :=
  le_add_of_nonneg_right (integral_nonneg fun _ ↦ le_max_right _ _)

/-- Raising the continuation price cannot increase the remaining gain. -/
theorem gain_anti : Antitone (streamGain g) := by
  intro x y h
  exact add_le_add le_rfl (integral_mono (stream_excess_integrable g y) (stream_excess_integrable g x)
    fun c ↦ max_le_max (sub_le_sub_left h c) le_rfl)

theorem gain_response (z : ℝ) :
    streamGain g z = g.d + g.response 1 z - g.rate*z := by
  have hc : (∫ _c, z ∂g.Λ) = g.rate*z := by rw [integral_const, smul_eq_mul]; rfl
  rw [streamGain, add_sub_assoc, ← hc, RunningGame.response,
    ← integral_sub (g.response_integrable _ _) (integrable_const z)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun c ↦ by
    simpa using (max_sub_sub_right c z z))

/-- The total rate controls the Lipschitz constant of the gain. -/
theorem gain_lip (x y : ℝ) : |streamGain g x - streamGain g y| ≤ g.rate * |x-y| := by
  have aux (u v : ℝ) : streamGain g u - streamGain g v ≤ g.rate * |u-v| := by
    rcases le_total u v with h | h
    · rw [gain_response, gain_response, abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [g.response_mono 1 h]
    · exact (sub_nonpos.mpr (gain_anti g h)).trans (mul_nonneg g.rate_nonneg (abs_nonneg _))
  exact abs_sub_le_iff.mpr ⟨aux x y, by rw [abs_sub_comm x y]; exact aux y x⟩

theorem gain_continuous : Continuous (streamGain g) := by
  simp_rw [funext (gain_response g)]
  exact (continuous_const.add (g.response_continuous continuous_const continuous_id')).sub
    (continuous_const.mul continuous_id')

variable {h : ℝ}

/-- Differential equation for the stream-only trajectory, including both endpoints. -/
theorem X_gain_deriv (hh : h ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt g.X (streamGain g (g.X h)) (Icc 0 1) h := by
  rw [gain_response]
  exact g.X_deriv hh

theorem weighted_all (hh : h ∈ Icc (0:ℝ) 1) : g.weighted h = g.Y h * h := by
  rcases hh.1.eq_or_lt with he | he
  · subst h; simp [g.weighted_zero]
  · exact g.weighted_eq he

/-- The time-weighted pending value has a regular derivative at zero. -/
theorem weighted_gain_deriv (hh : h ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt g.weighted (max g.a (g.X h) + h*streamGain g (g.Y h)) (Icc 0 1) h := by
  convert g.weighted_deriv hh using 1
  rw [RunningGame.pendingFlow, weighted_all g hh, g.scale_response hh.1, gain_response]
  ring

/-- Comparison at the last point where the difference is nonpositive. -/
theorem scalar_le {u v du dv : ℝ → ℝ}
    (hu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (du t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt v (dv t) (Icc 0 1) t)
    (h₀ : u 0 ≤ v 0)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, v t < u t → du t ≤ dv t) (hh : h ∈ Icc (0:ℝ) 1) :
    u h ≤ v h := by
  let f := fun t ↦ u t - v t
  have df (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt f (du t - dv t) (Icc 0 1) t := (hu t ht).sub (hv t ht)
  have cf : ContinuousOn f (Icc 0 1) := fun t ht ↦ (df t ht).continuousWithinAt
  have cc := (cf.mono (Icc_subset_Icc le_rfl hh.2)).preimage_isClosed_of_isClosed
    isClosed_Icc (isClosed_Iic (a := (0:ℝ)))
  obtain ⟨s, ⟨hs, hfs⟩, hm⟩ :=
    (isCompact_Icc.of_isClosed_subset cc inter_subset_left).exists_isGreatest
      ⟨0, left_mem_Icc.mpr hh.1, sub_nonpos.mpr h₀⟩
  have sub : Icc s h ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hs.1 hh.2
  have hf : AntitoneOn f (Icc s h) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (cf.mono sub)
      (fun t ht ↦ (df t (sub (interior_subset ht))).mono (interior_subset.trans sub))
    intro t ht
    rw [interior_Icc] at ht
    refine sub_nonpos.mpr (hd t ⟨hs.1.trans_lt ht.1, ht.2.trans_le hh.2⟩ ?_)
    by_contra! hle
    exact ht.1.not_ge (hm ⟨⟨hs.1.trans ht.1.le,ht.2.le⟩, sub_nonpos.mpr hle⟩)
  exact sub_nonpos.mp ((hf (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2).trans hfs)

/-- Access to the sure offer cannot lower the value. -/
theorem X_le_Y (hh : h ∈ Icc (0:ℝ) 1) : g.X h ≤ g.Y h := by
  rcases hh.1.eq_or_lt with he | he
  · subst h; simpa [RunningGame.Y, g.X_zero] using g.price
  apply le_of_mul_le_mul_right _ he
  rw [← weighted_all g hh]
  refine scalar_le (u := fun t ↦ g.X t * t)
    (fun t ht ↦ (X_gain_deriv g ht).mul (hasDerivAt_id' t |>.hasDerivWithinAt))
    (fun t ht ↦ weighted_gain_deriv g ht) (by simp [g.weighted_zero]) ?_ hh
  intro t ht hlt
  simp only [weighted_all g (Ioo_subset_Icc_self ht), mul_one] at *
  have hxy := lt_of_mul_lt_mul_right hlt ht.1.le
  linarith [le_max_right g.a (g.X t),
    mul_le_mul_of_nonneg_left (gain_anti g hxy.le) ht.1.le]

end ProphetSeparation.WidthBarrier
