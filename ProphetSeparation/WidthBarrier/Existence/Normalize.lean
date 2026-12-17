module

public import ProphetSeparation.WidthBarrier.Existence.Comparison
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalization and price clipping

Scaling the monetary units preserves the ratio. Clipping at the normalized
online value sends the expected excess to the drift.
`scale_online` and `scale_benchmark` give homogeneity. `online_pos` permits normalization.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real

variable (g : RunningGame)

/-- The pending value dominates the sure price. -/
theorem sure_le_online : g.a ≤ g.online := by
  simpa [RunningGame.Y, RunningGame.online] using
    g.Y_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

theorem Y_le_online {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : g.Y t ≤ g.online :=
  g.Y_mono ht (right_mem_Icc.mpr zero_le_one) ht.2

theorem X_le_online {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : g.X t ≤ g.online :=
  (X_le_Y g ht).trans (Y_le_online g ht)

/-- A constant lower bound for the stream derivative bounds the gain at the online value. -/
theorem gain_online_le : streamGain g g.online ≤ g.online := by
  let b := streamGain g g.online
  have hd (t) (_ : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun r ↦ b*r) b (Icc 0 1) t := by
    simpa using ((hasDerivAt_id' t).const_mul b).hasDerivWithinAt (s := Icc 0 1)
  have h := scalar_le hd (fun _ ht ↦ X_gain_deriv g ht) (by simp [g.X_zero])
    (fun _ ht _ ↦ gain_anti g (X_le_online g (Ioo_subset_Icc_self ht)))
    (right_mem_Icc.mpr zero_le_one)
  simpa [b] using h.trans (X_le_online g (right_mem_Icc.mpr zero_le_one))

/-- The online value covers the drift. -/
theorem drift_le_online : g.d ≤ g.online :=
  (drift_le_gain g _).trans (gain_online_le g)

/-- With a positive benchmark the online value is strictly positive. -/
theorem online_pos (hb : 0 < g.benchmark) : 0 < g.online := by
  by_contra! hn
  have ha := (sure_le_online g).trans hn
  have h := gain_online_le g
  rw [le_antisymm hn (g.price.trans (sure_le_online g)), gain_zero] at h
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (g.positive.mono fun _ hc ↦ hc.le : 0 ≤ᵐ[g.Λ] id) g.moment).mp
      (le_antisymm (by exact (le_add_of_nonneg_left g.drift).trans h) g.firstMoment_nonneg)
  have hμ : g.Λ = 0 := by
    have hu : ∀ᵐ _c ∂g.Λ, False := (g.positive.and hz).mono fun _ hc ↦ hc.1.ne' hc.2
    simpa [ae_iff] using hu
  simp [RunningGame.benchmark, hμ] at hb
  linarith [drift_le_online g]

variable {k : ℝ} (hk : 0 < k)

include hk in
/-- Scale monetary quantities while keeping the arrival times fixed. -/
def scaleGame : RunningGame where
  a := k*g.a
  d := k*g.d
  Λ := g.Λ.map (fun c ↦ k*c)
  price := mul_nonneg hk.le g.price
  drift := mul_nonneg hk.le g.drift
  finite := by infer_instance
  positive := (ae_map_iff (show Measurable (fun c : ℝ ↦ k*c) from
      measurable_const.mul measurable_id').aemeasurable
    measurableSet_Ioi).mpr (g.positive.mono fun _ hc ↦ mul_pos hk hc)
  moment := (integrable_map_measure measurable_id.aestronglyMeasurable
    (show Measurable (fun c : ℝ ↦ k*c) from
      measurable_const.mul measurable_id').aemeasurable).mpr (g.moment.const_mul k)

theorem scale_rate : (scaleGame g hk).rate = g.rate := by
  simp [RunningGame.rate, Measure.real, scaleGame,
    Measure.map_apply (show Measurable (fun c : ℝ ↦ k*c) from
      measurable_const.mul measurable_id') MeasurableSet.univ]

/-- The gain scales with both the offer and the continuation price. -/
theorem scale_gain (z : ℝ) : streamGain (scaleGame g hk) (k*z) = k*streamGain g z := by
  simp only [streamGain, scaleGame, integral_map (show Measurable (fun c : ℝ ↦ k*c) from
      measurable_const.mul measurable_id').aemeasurable
    (show Measurable (fun c : ℝ ↦ max (c-k*z) 0) from
      (measurable_id'.sub measurable_const).sup measurable_const).aestronglyMeasurable,
    mul_add, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun c ↦ by
    dsimp only
    rw [mul_max_of_nonneg _ _ hk.le, mul_sub, mul_zero])

/-- The tail integral scales by a change of variables. -/
theorem scale_benchmark : (scaleGame g hk).benchmark = k*g.benchmark := by
  let m := scaleGame g hk
  have ht (z : ℝ) : m.Λ.real (Ioi (k*z)) = g.Λ.real (Ioi z) := by
    simp only [m, scaleGame, Measure.real, Measure.map_apply (show Measurable (fun c : ℝ ↦ k*c) from
      measurable_const.mul measurable_id')
      measurableSet_Ioi]
    apply congrArg ENNReal.toReal
    apply congrArg g.Λ
    ext c
    exact mul_lt_mul_iff_right₀ hk
  have he := integral_comp_mul_left_Ioi' (fun z ↦ 1 - exp (-(m.Λ.real (Ioi z)))) g.a hk
  simp_rw [ht, smul_eq_mul] at he
  unfold RunningGame.benchmark
  rw [mul_add, mul_add, he]
  rfl

/-- The scaled paths solve the equations of the scaled game. -/
theorem scale_online : (scaleGame g hk).online = k*g.online := by
  let m := scaleGame g hk
  have dx (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun r ↦ k*g.X r) (streamGain m (k*g.X t)) (Icc 0 1) t := by
    rw [scale_gain]
    exact (X_gain_deriv g ht).const_mul k
  have dy (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun r ↦ k*g.Y r * r)
        (max m.a (k*g.X t) + t*streamGain m (k*g.Y t)) (Icc 0 1) t := by
    rw [scale_gain, show m.a = k*g.a from rfl, ← mul_max_of_nonneg _ _ hk.le,
      mul_left_comm t k, ← mul_add]
    simp_rw [mul_assoc k]
    exact (weighted_product_deriv g ht).const_mul k
  have hc := (compare_paths (x := fun t ↦ k*g.X t) (y := fun t ↦ k*g.Y t)
    (G := streamGain m) m (by simp [g.X_zero]) (by simp [RunningGame.Y, m, scaleGame])
    dx dy (le_refl 0) (by simp) (by simp) (by simp) (right_mem_Icc.mpr zero_le_one)).2
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at hc
  exact hc

end ProphetSeparation.WidthBarrier
