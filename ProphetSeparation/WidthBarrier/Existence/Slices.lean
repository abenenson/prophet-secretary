module

public import ProphetSeparation.WidthBarrier.BaseGame
import ProphetSeparation.WidthBarrier.MaximumLaw
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Limits of dominated slices

For `shrinking_slices`, restrict the stream to shrinking closed intervals and normalize.
Exchange of two independent marks gives the strict tail mean on every slice.
Threshold ties have zero time measure, so the exposures converge to those
of the point mass. The strict tail mean remains one half in the limit.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Set Filter Topology ProbabilityTheory
namespace Shrink

private lemma slice_exists (M : Minimizer) {E : Set ℝ} (he : MeasurableSet E)
    (h : 0 < M.g.Λ E) : ∃ r : Slice M.g, ∀ᵐ c ∂r.ν, c ∈ E := by
  have hp : 0 < M.g.Λ.real E := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  refine ⟨⟨ProbabilityTheory.cond M.g.Λ E, cond_isProbabilityMeasure h.ne', min 1 (M.g.Λ.real E),
    lt_min one_pos hp, min_le_left _ _, ?_⟩, ae_cond_mem he⟩
  have hm : ENNReal.ofReal (min 1 (M.g.Λ.real E)) ≤ M.g.Λ E :=
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top _ _))
  unfold ProbabilityTheory.cond
  refine le_trans (b := M.g.Λ E • (M.g.Λ E)⁻¹ • M.g.Λ.restrict E) ?_ ?_
  · intro s
    rw [smul_apply, smul_apply]
    exact mul_le_mul_left hm _
  rw [smul_smul, ENNReal.mul_inv_cancel h.ne' (measure_ne_top _ _), one_smul]
  exact Measure.restrict_le_self

private lemma tail_int (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun c ↦ μ.real (Ioi c)) μ := by
  have hm : Measurable fun c ↦ μ.real (Ioi c) :=
    Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun c ↦ by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)

private lemma half_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (∫ c, μ.real (Ioi c) ∂μ) = 1/2 := by
  let f := fun x y : ℝ ↦ if x < y then (1:ℝ) else 0
  have hm : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_const measurable_const
  have hi : Integrable (Function.uncurry f) (μ.prod μ) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      simp only [Function.uncurry, f]
      split <;> simp)
  have ha (x : ℝ) : (∫ y, f x y ∂μ) = μ.real (Ioi x) := by
    rw [show f x = (Ioi x).indicator (fun _ ↦ (1:ℝ)) from by ext; simp [f, indicator],
      integral_indicator measurableSet_Ioi, setIntegral_const]
    simp
  have hb (y : ℝ) : (∫ x, f x y ∂μ) = 1 - μ.real (Ioi y) := by
    rw [show (fun x ↦ f x y) = (Iio y).indicator (fun _ ↦ (1:ℝ)) from by
      ext; simp [f, indicator], integral_indicator measurableSet_Iio, setIntegral_const,
      measureReal_congr Iio_ae_eq_Iic, ← compl_Ioi, measureReal_compl measurableSet_Ioi]
    simp
  have he := integral_integral_swap hi
  simp_rw [ha, hb] at he
  rw [integral_sub (integrable_const _) (tail_int μ), integral_const, probReal_univ,
    one_smul] at he
  linarith

private lemma tie_null {f : ℝ → ℝ} {l : ℝ} (hl : 0 < l) (hf : lowerSlope f l)
    (v : ℝ) : ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) 1 → f (1-t) ≠ v := by
  rw [ae_iff]
  apply Subsingleton.measure_zero
  simp only [not_forall, not_not, Ne, exists_prop]
  have hm (u w : ℝ) (hu : u ∈ Icc (0:ℝ) 1 ∧ f (1-u) = v)
      (hw : w ∈ Icc (0:ℝ) 1 ∧ f (1-w) = v) (h : u < w) : False := by
    have hd := hf (1-w) (1-u) (by linarith [hw.1.2]) (by linarith) (by linarith [hu.1.1])
    linarith [hu.2, hw.2, mul_pos hl (sub_pos.mpr h)]
  intro u hu w hw
  exact le_antisymm (not_lt.mp (hm _ _ hw hu)) (not_lt.mp (hm _ _ hu hw))

/-- Width of the support interval at step i. -/
def sliceRadius (i : ℕ) : ℝ := 1/((i:ℝ)+1)

private lemma sliceRadius_zero : Tendsto sliceRadius atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

variable (M : Minimizer) {v : ℝ} (r : ℕ → Slice M.g)
    (hs : ∀ i, ∀ᵐ c ∂(r i).ν, c ∈ Icc v (v + sliceRadius i))

private lemma ties_null (s v : ℝ) :
    ∀ᵐ u ∂volume, u ∈ Icc (0:ℝ) 1 → threshold M.g s u ≠ v := by
  filter_upwards [tie_null M.slope_pos M.alone_slope v,
    tie_null M.slope_pos M.pending_slope v] with u hu hw
  intro h
  unfold threshold
  split
  · exact hw h
  exact hu h

include hs

private lemma accept_limit (s u : ℝ) (hu : threshold M.g s u ≠ v) :
    Tendsto (fun i ↦ ∫ c, accept M.g s u c ∂(r i).ν) atTop
      (𝓝 (∫ c, accept M.g s u c ∂Measure.dirac v)) := by
  rw [integral_dirac]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [sliceRadius_zero.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hu)))]
    with i hi
  have he : (∫ _c, accept M.g s u v ∂(r i).ν) = accept M.g s u v := by simp
  refine he.symm.trans (integral_congr_ae ?_)
  filter_upwards [hs i] with c hc
  unfold accept
  rcases hu.lt_or_gt with h|h
  · rw [ite_eq_left h, ite_eq_left (h.trans_le hc.1)]
  rw [abs_of_pos (sub_pos.mpr h)] at hi
  have h' : c < threshold M.g s u := by linarith [hc.2]
  simp [not_lt.mpr h.le, not_lt.mpr h'.le]

private lemma exposure_limit (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i ↦ exposure M.g (r i).ν s t) atTop
      (𝓝 (exposure M.g (Measure.dirac v) s t)) := by
  unfold exposure
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ 1) (Eventually.of_forall fun i ↦ ?_) (Eventually.of_forall fun i ↦ ?_)
    intervalIntegrable_const ?_
  · exact (intervalIntegrable_iff.mp (exposure_integrable M.g (r i).ν s t)).aestronglyMeasurable
  · refine ae_of_all _ fun u _ ↦ ?_
    have h : ∀ᵐ c ∂(r i).ν, ‖accept M.g s u c‖ ≤ 1 :=
      ae_of_all _ fun c ↦ by unfold accept; split <;> simp
    simpa using norm_integral_le_of_norm_le_const h
  filter_upwards [ties_null M s v] with u hu
  rw [uIoc_of_le ht.1]
  exact fun h ↦ accept_limit M r hs s u (hu ⟨h.1.le, h.2.trans ht.2⟩)

private lemma mark_error (i : ℕ) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(∫ c, markTerm M.g (r i).ν s t c ∂(r i).ν) -
      max (v - threshold M.g s t) 0 * (exposure M.g (r i).ν s t - 1/2)‖ ≤
        sliceRadius i := by
  let : NoAtoms M.g.Λ := M.atomless
  let := singleton_null M.g.Λ
  let : NullSingletonClass (r i).ν :=
    ⟨fun c ↦ (r i).absolutelyContinuous (measure_singleton c)⟩
  let a := max (v - threshold M.g s t) 0
  let e := exposure M.g (r i).ν s t
  let f := fun c ↦ a * (e - (r i).ν.real (Ioi c))
  have hi := (integrable_const e).sub (tail_int (r i).ν)
  have hf : Integrable f (r i).ν := hi.const_mul _
  have he : (∫ c, f c ∂(r i).ν) = a * (e - 1/2) := by
    unfold f
    rw [integral_const_mul, integral_sub (integrable_const _) (tail_int _), half_tail]
    simp
  rw [← he, ← integral_sub (mark_integrable M (r i) s ht) hf]
  have hb : ∀ᵐ c ∂(r i).ν, ‖markTerm M.g (r i).ν s t c - f c‖ ≤ sliceRadius i := by
    filter_upwards [hs i] with c hc
    have h₁ : e ∈ Icc 0 1 := by
      simpa [e] using exposure_bounds M.g (r i).ν s ht
    have h₂ : (r i).ν.real (Ioi c) ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have h₃ : |e - (r i).ν.real (Ioi c)| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans h₁.2,
        (sub_le_self _ h₁.1).trans h₂⟩
    have hm : (c - threshold M.g s t) * accept M.g s t c =
        max (c - threshold M.g s t) 0 := by
      unfold accept
      split
      next h => rw [mul_one, max_eq_left (sub_nonneg.mpr h.le)]
      next h => rw [mul_zero, max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
    unfold markTerm f a e
    rw [hm, ← sub_mul, Real.norm_eq_abs, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) h₃).trans
      ((abs_max_sub_max_le_abs _ _ _).trans ?_)
    rw [sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr hc.1)]
    linarith [hc.2]
  simpa using norm_integral_le_of_norm_le_const hb

private def limitTerm (v s t : ℝ) :=
  survives M.g s t * (max (v - threshold M.g s t) 0 *
    (exposure M.g (Measure.dirac v) s t - 1/2))

private lemma term_limit (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i ↦ depletionTerm M.g (r i).ν s t) atTop (𝓝 (limitTerm M v s t)) := by
  apply tendsto_const_nhds.mul
  have hm := ((exposure_limit M r hs s ht).sub_const (1/2)).const_mul
    (max (v - threshold M.g s t) 0)
  apply hm.congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds sliceRadius_zero
    (fun i ↦ dist_nonneg) ?_
  intro i
  dsimp only
  rw [dist_comm, dist_eq_norm]
  exact mark_error M r hs i s ht

private lemma time_limit (s : ℝ) :
    Tendsto (fun i ↦ ∫ t in (0:ℝ)..1, depletionTerm M.g (r i).ν s t) atTop
      (𝓝 (∫ t in (0:ℝ)..1, limitTerm M v s t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ M.cap) (Eventually.of_forall fun i ↦ ?_) (Eventually.of_forall fun i ↦ ?_)
    intervalIntegrable_const ?_
  · exact (intervalIntegrable_iff.mp ((depletion_iterated M (r i)).2.1 s)).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    exact ae_of_all _ fun t ht ↦ depletion_bound M (r i) s (Ioc_subset_Icc_self ht)
  rw [uIoc_of_le zero_le_one]
  exact ae_of_all _ fun t ht ↦ term_limit M r hs s (Ioc_subset_Icc_self ht)

private lemma average_limit :
    Tendsto (fun i ↦ depletion M.g (r i).ν) atTop
      (𝓝 (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, limitTerm M v s t)) := by
  unfold depletion
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ M.cap) (Eventually.of_forall fun i ↦ ?_) (Eventually.of_forall fun i ↦ ?_)
    intervalIntegrable_const (ae_of_all _ fun s _ ↦ time_limit M r hs s)
  · exact (intervalIntegrable_iff.mp (depletion_iterated M (r i)).2.2).aestronglyMeasurable
  refine ae_of_all _ fun s _ ↦ ?_
  have hb : ∀ t ∈ uIoc (0:ℝ) 1, ‖depletionTerm M.g (r i).ν s t‖ ≤ M.cap := by
    rw [uIoc_of_le zero_le_one]
    exact fun _ ht ↦ depletion_bound M (r i) s (Ioc_subset_Icc_self ht)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

end Shrink

/-- A positive-mass interval to the right of v at every scale suffices for
the limiting depletion formula, including its half-rank term. -/
theorem shrinking_slices (M : Minimizer) {v : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → 0 < M.g.Λ (Icc v (v+ε))) :
    ∃ tail : ℕ → Slice M.g, Tendsto (fun i ↦ depletion M.g (tail i).ν) atTop
      (𝓝 (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, survives M.g s t *
        (max (v - threshold M.g s t) 0 *
          (exposure M.g (Measure.dirac v) s t - 1/2)))) := by
  choose r hr using fun i ↦ Shrink.slice_exists M measurableSet_Icc
    (h (Shrink.sliceRadius i) (by unfold Shrink.sliceRadius; positivity))
  exact ⟨r, Shrink.average_limit M r hr⟩

end ProphetSeparation.WidthBarrier
