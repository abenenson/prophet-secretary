module

public import ProphetSeparation.WidthBarrier.Existence.Gain
public import ProphetSeparation.WidthBarrier.Strips
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lower slopes for the two running thresholds

For `lowerSlopes`, freeze the increasing parts of the pending flow at the current horizon.
The resulting smooth comparison from the right avoids differentiating
either the maximum or an aggregate gain at an atom.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Real MeasureTheory Set Filter Topology

private lemma lower_of_deriv {f df : ℝ → ℝ} {l : ℝ}
    (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ h ∈ Ioo (0:ℝ) 1, HasDerivAt f (df h) h)
    (hl : ∀ h ∈ Ioo (0:ℝ) 1, l ≤ df h) : lowerSlope f l := by
  intro u v hu huv hv
  rcases huv.eq_or_lt with rfl|h
  · simp
  have hs := Ioo_subset_Ioo hu hv
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f df h (hf.mono (Icc_subset_Icc hu hv))
    (fun x hx ↦ hd x (hs hx))
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((hl c (hs hc)).trans_eq he)

variable (g : RunningGame)

/-- The stream threshold increases at least at the drift rate. -/
theorem alone_lowerSlope : lowerSlope g.X g.d := by
  apply lower_of_deriv (df := fun h ↦ streamGain g (g.X h))
  · exact fun _ hh ↦ (X_gain_deriv g hh).continuousWithinAt
  · exact fun _ hh ↦ (X_gain_deriv g (Ioo_subset_Icc_self hh)).hasDerivAt
      (Icc_mem_nhds hh.1 hh.2)
  exact fun _ _ ↦ drift_le_gain g _

/-- Common lower bound for the growth of both thresholds per unit horizon. -/
def commonSlope := g.d * Real.exp (-g.rate) / 2

/-- A positive drift makes the common lower slope strictly positive. -/
theorem commonSlope_pos (hd : 0 < g.d) : 0 < commonSlope g := by
  unfold commonSlope
  positivity

private def flow (h : ℝ) := max g.a (g.X h) + h * streamGain g (g.Y h)

private def gap (h : ℝ) := h * flow g h - g.weighted h

private def frozen (h t : ℝ) :=
  t * max g.a (g.X h) + t^2 * (streamGain g (g.Y h) + g.rate * g.Y h)
    - (1+g.rate*t)*g.weighted t

private lemma frozen_eq {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) : frozen g h h = gap g h := by
  unfold frozen gap flow
  rw [weighted_all g hh]
  ring

private lemma frozen_le {h t : ℝ} (hh : h ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hlt : h ≤ t) : frozen g h t ≤ gap g t := by
  rw [← frozen_eq g ht]
  unfold frozen
  refine sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (g.X_mono hh ht hlt)) ht.1) ?_) le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
  have h := (le_abs_self _).trans (gain_lip g (g.Y h) (g.Y t))
  rw [abs_of_nonpos (sub_nonpos.mpr (g.Y_mono hh ht hlt))] at h
  linarith

private lemma frozen_deriv {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (frozen g h) (h * streamGain g (g.Y h) - g.rate * gap g h)
      (Icc 0 1) h := by
  have ht := (hasDerivAt_id' h).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have hd := ((ht.mul_const (max g.a (g.X h))).add
    ((ht.pow 2).mul_const (streamGain g (g.Y h) + g.rate * g.Y h))).sub
      (((ht.const_mul g.rate).const_add 1).mul (weighted_gain_deriv g hh))
  convert hd using 1
  · rfl
  unfold gap flow
  rw [weighted_all g hh]
  norm_num
  ring

private def barrier (f : ℝ → ℝ) (t : ℝ) := g.d*t^2/2 - exp (g.rate*t) * f t

private lemma barrier_cont : ContinuousOn (barrier g (gap g)) (Icc 0 1) := by
  have hx : ContinuousOn g.X (Icc 0 1) :=
    fun _ hh ↦ (X_gain_deriv g hh).continuousWithinAt
  have hw : ContinuousOn g.weighted (Icc 0 1) :=
    fun _ hh ↦ (weighted_gain_deriv g hh).continuousWithinAt
  have hy := (gain_continuous g).comp_continuousOn g.Y_continuous
  unfold barrier gap flow
  fun_prop

private lemma barrier_deriv {h : ℝ} (hh : h ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (barrier g (frozen g h))
      (h * (g.d - exp (g.rate*h) * streamGain g (g.Y h))) (Ici h) h := by
  have ht := (hasDerivAt_id' h).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have hc := Ico_subset_Icc_self hh
  have hd := (((ht.pow 2).const_mul g.d).div_const 2).sub
    ((ht.const_mul g.rate).exp.mul (frozen_deriv g hc))
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin _
    (mem_of_superset (Icc_mem_nhdsGE hh.2) (Icc_subset_Icc hh.1 le_rfl))
  convert hd using 1
  · rfl
  rw [frozen_eq g hc]
  norm_num
  ring

private lemma barrier_nonpos {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    barrier g (gap g) h ≤ 0 := by
  refine image_le_of_liminf_slope_right_le_deriv_boundary (barrier_cont g)
    (B := fun _ ↦ 0) (B' := fun _ ↦ 0) (by simp [barrier, gap, g.weighted_zero])
    continuousOn_const (fun x _ ↦ hasDerivWithinAt_const x _ _) ?_ hh
  intro x hx r hr
  have hc := Ico_subset_Icc_self hx
  have he : 1 ≤ exp (g.rate*x) := one_le_exp_iff.mpr (mul_nonneg g.rate_nonneg hx.1)
  have hg := drift_le_gain g (g.Y x)
  have hb : g.d ≤ exp (g.rate*x) * streamGain g (g.Y x) :=
    hg.trans (le_mul_of_one_le_left (g.drift.trans hg) he)
  have hm := (barrier_deriv g hx).liminf_right_slope_le
    ((mul_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.mpr hb)).trans_lt hr)
  refine (hm.and_eventually (eventually_mem_set.mpr (Ioc_mem_nhdsGT hx.2))).mono ?_
  rintro z ⟨hz, hz'⟩
  refine lt_of_le_of_lt ?_ hz
  rw [slope_def_field, slope_def_field, div_le_div_iff_of_pos_right (sub_pos.mpr hz'.1)]
  unfold barrier
  rw [frozen_eq g hc]
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (frozen_le g hc ⟨hx.1.trans hz'.1.le, hz'.2⟩ hz'.1.le) (exp_pos _).le)) le_rfl

private lemma gap_lower {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    commonSlope g * h^2 ≤ gap g h := by
  have h := sub_nonpos.mp (barrier_nonpos g hh)
  have he := exp_le_exp.mpr (mul_le_of_le_one_right g.rate_nonneg hh.2)
  have hd := g.drift
  have hg := nonneg_of_mul_nonneg_right (le_trans (by positivity) h) (exp_pos _)
  unfold commonSlope
  rw [exp_neg]
  have hp := exp_pos g.rate
  field_simp
  linarith [h.trans (mul_le_mul_of_nonneg_right he hg)]

private lemma Y_deriv {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    HasDerivAt g.Y (gap g h / h^2) h := by
  have hw := (weighted_gain_deriv g (Ioo_subset_Icc_self hh)).hasDerivAt
    (Icc_mem_nhds hh.1 hh.2)
  have hd := hw.div (hasDerivAt_id' h) hh.1.ne'
  rw [show gap g h = flow g h * h - g.weighted h * 1 by unfold gap; ring]
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hh.1] with t ht
  simp [g.weighted_eq ht, ht.ne']

/-- The same lower slope holds with and without the pending sure offer. -/
theorem lowerSlopes : lowerSlope g.X (commonSlope g) ∧ lowerSlope g.Y (commonSlope g) := by
  constructor
  · intro u v hu huv hv
    have he : exp (-g.rate) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr g.rate_nonneg)
    have hl : commonSlope g ≤ g.d := by
      unfold commonSlope
      linarith [g.drift, mul_le_of_le_one_right g.drift he]
    exact (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr huv)).trans
      (alone_lowerSlope g u v hu huv hv)
  exact lower_of_deriv g.Y_continuous (fun _ hh ↦ Y_deriv g hh)
    (fun _ hh ↦ (le_div_iff₀ (pow_pos hh.1 2)).mpr (gap_lower g (Ioo_subset_Icc_self hh)))

/-- Time spent within distance r of a mark, in the remaining-time coordinate. -/
theorem slope_band {f : ℝ → ℝ} {l : ℝ} (hl : 0 < l) (hf : lowerSlope f l)
    (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume.restrict (Ioc (0:ℝ) 1)).real {t | |x - f t| ≤ r} ≤ 2*r/l := by
  let A := {t | |x - f t| ≤ r} ∩ Ioc 0 1
  have aux (u : ℝ) (hu : u ∈ A) (v : ℝ) (hv : v ∈ A) (h : u ≤ v) :
      v-u ≤ 2*r/l := by
    rw [le_div_iff₀ hl]
    have h₁ : |x - f u| ≤ r := hu.1
    have h₂ : |x - f v| ≤ r := hv.1
    linarith [hf u v hu.2.1.le h hv.2.2, (abs_le.mp h₁).2, (abs_le.mp h₂).1]
  have he : Metric.ediam A ≤ ENNReal.ofReal (2*r/l) := by
    apply Metric.ediam_le_of_forall_dist_le
    intro u hu v hv
    rw [Real.dist_eq, abs_sub_le_iff]
    rcases le_total u v with h | h
    · exact ⟨by linarith [aux _ hu _ hv h], aux _ hu _ hv h⟩
    exact ⟨aux _ hv _ hu h, by linarith [aux _ hv _ hu h]⟩
  rw [Measure.real, Measure.restrict_apply' measurableSet_Ioc]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((Real.volume_le_diam A).trans he)

end ProphetSeparation.WidthBarrier
