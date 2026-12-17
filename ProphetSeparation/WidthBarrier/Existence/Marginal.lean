module

public import ProphetSeparation.WidthBarrier.Existence.Bracket
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marginal value of adding a stream mark

The derivative in `marginal_deriv` is the probability of acceptance at a random test
time. The identity `score_down` integrates these mark values against the intensity.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Real MeasureTheory Set Filter Topology
namespace Variation

/-- Uniform time law, with the interval endpoints used by the interval integral. -/
abbrev clockLaw := volume.restrict (Ioc (0:ℝ) 1)

/-- Independent dates for the sure offer and a test mark. -/
abbrev squareLaw := clockLaw.prod clockLaw

variable (g : RunningGame)

lemma clock_ae : ∀ᵐ t ∂clockLaw, t ∈ Icc (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Ioc_subset_Icc_self ht

lemma square_ae : ∀ᵐ p ∂squareLaw, p.2 ∈ Icc (0:ℝ) 1 := by
  exact Measure.quasiMeasurePreserving_snd.ae clock_ae

lemma threshold_ae_ne (hd : 0 < g.d) (c : ℝ) :
    ∀ᵐ p ∂squareLaw, threshold g p.1 p.2 ≠ c := by
  have flip {f : ℝ → ℝ} (hf : InjOn f (Icc 0 1)) :
      InjOn (fun t ↦ f (1-t)) (Icc (0:ℝ) 1) := by
    intro x hx y hy h
    linarith [hf (flip_mem hx) (flip_mem hy) h]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (threshold_measurable g) (measurable_const (a := c))).compl).mpr
  refine ae_of_all _ fun s ↦ ?_
  filter_upwards [clock_ae, ae_restrict_of_ae (ae_no_tie (flip (strictX hd).injOn) c),
    ae_restrict_of_ae (ae_no_tie (flip (strictY hd).injOn) c)] with t ht hx hy
  unfold threshold
  split
  · exact hy ht
  · exact hx ht

/-- Online response to adding intensity at a single price. -/
def marginal (c : ℝ) := score g (fun z ↦ max (c-z) 0)

/-- Acceptance probability of a mark inserted at a uniform date. -/
def chance (c : ℝ) := ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
  survives g s t * accept g s t c

/-- Marginal contribution for a fixed pair of dates. -/
def increment (c : ℝ) (p : ℝ × ℝ) := survives g p.1 p.2 * max (c - threshold g p.1 p.2) 0

lemma increment_meas (c : ℝ) : Measurable (increment g c) :=
  kernel_meas g (measurable_const.sub measurable_id' |>.max measurable_const)

lemma increment_bound (c : ℝ) {p : ℝ × ℝ} (ht : p.2 ∈ Icc (0:ℝ) 1) :
    ‖increment g c p‖ ≤ |c| := by
  apply kernel_bound g (q := fun z ↦ max (c-z) 0) _ p.1 ht
  intro z hz
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ hz).trans (le_abs_self _)) (abs_nonneg _)

lemma increment_int (c : ℝ) : Integrable (increment g c) squareLaw :=
  Integrable.of_bound (increment_meas g c).aestronglyMeasurable |c|
    (square_ae.mono fun _ ht ↦ increment_bound g c ht)

lemma marginal_eq (c : ℝ) : marginal g c = ∫ p, increment g c p ∂squareLaw := by
  rw [integral_prod _ (increment_int g c)]
  simp only [marginal, score, intervalIntegral.integral_of_le zero_le_one, increment, clockLaw]

lemma increment_deriv (c : ℝ) {p : ℝ × ℝ} (ht : threshold g p.1 p.2 ≠ c) :
    HasDerivAt (fun x ↦ increment g x p) (survives g p.1 p.2 * accept g p.1 p.2 c) c := by
  apply HasDerivAt.const_mul
  unfold accept
  split
  · next h =>
      apply ((hasDerivAt_id' c).sub_const (threshold g p.1 p.2)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with x hx
      exact max_eq_left (sub_nonneg.mpr (le_of_lt hx))
  · next h =>
      apply (hasDerivAt_const c (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (lt_of_le_of_ne (not_lt.mp h) ht.symm)] with x hx
      exact max_eq_right (sub_nonpos.mpr (le_of_lt hx))

lemma increment_lip {p : ℝ × ℝ} (ht : p.2 ∈ Icc (0:ℝ) 1) :
    LipschitzOnWith (Real.nnabs 1) (fun x ↦ increment g x p) univ := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x _ y _
  have h := survives_bounds g p.1 ht
  simp only [Real.dist_eq, increment, ← mul_sub, abs_mul, abs_of_nonneg h.1, Real.coe_nnabs,
    abs_one, one_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) h.2).trans
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  simp

/-- The derivative counts qualifying arrivals. Strict slopes remove ties even for
an atomic stream law. -/
theorem marginal_deriv (hd : 0 < g.d) (c : ℝ) :
    HasDerivAt (marginal g) (chance g c) c := by
  let F' (p : ℝ × ℝ) := survives g p.1 p.2 * accept g p.1 p.2 c
  have hm : Measurable F' := (survives_measurable g).mul
    (Measurable.ite (measurableSet_lt (threshold_measurable g) measurable_const)
      measurable_const measurable_const)
  obtain ⟨hi, hl⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (F := increment g)
    (F' := F') (bound := fun _ ↦ 1) (univ_mem (f := 𝓝 c))
    (.of_forall fun x ↦ (increment_meas g x).aestronglyMeasurable)
    (increment_int g c) hm.aestronglyMeasurable (square_ae.mono fun _ ht ↦ increment_lip g ht)
    (integrable_const _) ((threshold_ae_ne g hd c).mono fun _ ht ↦ increment_deriv g c ht)
  rw [integral_prod F' hi] at hl
  rw [show marginal g = _ from funext (marginal_eq g)]
  simpa only [chance, intervalIntegral.integral_of_le zero_le_one, clockLaw, F'] using hl

lemma score_square {q : ℝ → ℝ} {C : ℝ} (hm : Measurable q)
    (hb : ∀ z, 0 ≤ z → |q z| ≤ C) :
    score g q = ∫ p, survives g p.1 p.2 * q (threshold g p.1 p.2) ∂squareLaw := by
  rw [integral_prod _ (Integrable.of_bound (kernel_meas g hm).aestronglyMeasurable C
    (square_ae.mono fun p ht ↦ kernel_bound g hb p.1 ht))]
  simp only [score, clockLaw, intervalIntegral.integral_of_le zero_le_one]

lemma joint_int (o : Optimum) :
    Integrable (Function.uncurry (increment o.g)) (o.g.Λ.prod squareLaw) := by
  have hm : Measurable (Function.uncurry (increment o.g)) :=
    ((survives_measurable o.g).comp measurable_snd).mul
      ((measurable_fst.sub ((threshold_measurable o.g).comp measurable_snd)).max measurable_const)
  refine Integrable.of_bound hm.aestronglyMeasurable o.cap ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae o.marks_le,
    Measure.quasiMeasurePreserving_fst.ae o.g.positive, Measure.quasiMeasurePreserving_snd.ae
      square_ae] with p hp hc ht
  exact (increment_bound o.g p.1 ht).trans ((abs_of_pos hc).trans_le hp)

lemma marginal_int (o : Optimum) : Integrable (marginal o.g) o.g.Λ := by
  rw [show marginal o.g = _ from funext (marginal_eq o.g)]
  exact (joint_int o).integral_prod_left

/-- Removing a fraction of the intensity integrates the individual mark responses. -/
theorem score_down (o : Optimum) :
    score o.g (fun z ↦ o.g.d - streamGain o.g z) = -(∫ c, marginal o.g c ∂o.g.Λ) := by
  have hb : ∀ z, 0 ≤ z → |o.g.d - streamGain o.g z| ≤ 1 := by
    intro z hz
    rw [abs_of_nonpos (sub_nonpos.mpr (drift_le_gain o.g z))]
    linarith [gain_anti o.g hz, o.norm, o.g.drift]
  rw [score_square o.g (q := fun z ↦ o.g.d - streamGain o.g z)
      (measurable_const.sub (gain_continuous _).measurable) hb,
    show marginal o.g = _ from funext (marginal_eq o.g),
    integral_integral_swap (joint_int o), ← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun p ↦ ?_
  simp only [increment, streamGain, integral_const_mul]
  ring

lemma clock_pos {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1) (h : l < u) :
    0 < clockLaw (Ioo l u) := by
  have hs : Ioo l u ⊆ Ioc (0:ℝ) 1 := fun _ ht ↦
    ⟨hl.trans_lt ht.1, ht.2.le.trans hu⟩
  rw [clockLaw, Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hs,
    Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)

/-- Positive at the sure price by taking an early sure date and a late stream test. -/
theorem marginal_positive (o : Optimum) : 0 < marginal o.g o.g.a := by
  have hp : 0 ≤ᵐ[squareLaw] increment o.g o.g.a := square_ae.mono fun p ht ↦
    mul_nonneg (survives_bounds o.g p.1 ht).1 (le_max_right _ _)
  rw [marginal_eq, integral_pos_iff_support_of_nonneg_ae hp (increment_int _ _)]
  have hl : 0 < 1-o.A := by linarith [o.sure.2]
  have hu : 1-o.A < 1 := sub_lt_self _ o.sure.1
  have hpos : 0 < squareLaw (Ioo 0 (1-o.A) ×ˢ Ioo (1-o.A) 1) := by
    rw [squareLaw, Measure.prod_prod]
    exact ENNReal.mul_pos (clock_pos le_rfl hu.le hl).ne' (clock_pos hl.le le_rfl hu).ne'
  refine hpos.trans_le (measure_mono ?_)
  rintro ⟨s,t⟩ ⟨hs,ht⟩
  have hs' := flip_mem (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1.le, hs.2.le.trans hu.le⟩)
  have ht' := flip_mem (show t ∈ Icc (0:ℝ) 1 from ⟨hl.le.trans ht.1.le, ht.2.le⟩)
  have hx : ¬o.g.X (1-s) < o.g.a := mt (sure_iff o _ hs').mp
    (not_lt.mpr (by linarith [hs.2]))
  have hy : o.g.X (1-t) < o.g.a := (sure_iff o _ ht').mpr (by linarith [ht.1])
  change survives o.g s t * max (o.g.a - threshold o.g s t) 0 ≠ 0
  rw [survives, ite_eq_right (fun e ↦ hx e.2), threshold,
    ite_eq_right (not_le.mpr (hs.2.trans ht.1))]
  exact (mul_pos (exp_pos _) (lt_of_lt_of_le (sub_pos.mpr hy) (le_max_left _ _))).ne'

/-- A price at least as high as the initial value qualifies at almost every test date. -/
lemma chance_full (hd : 0 < g.d) {v : ℝ} (hv : g.Y 1 ≤ v) :
    chance g v = score g (fun _ ↦ 1) := by
  let q : ℝ → ℝ := fun z ↦ if z < v then 1 else 0
  have hm : Measurable q := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hb (z : ℝ) (_ : 0 ≤ z) : |q z| ≤ 1 := by unfold q; split <;> simp
  change score g q = _
  rw [score_square g hm hb, score_square g (q := fun _ ↦ 1) (C := 1) measurable_const
    (fun _ _ ↦ by simp)]
  apply integral_congr_ae
  filter_upwards [square_ae, threshold_ae_ne g hd v] with p ht hn
  have h := flip_mem ht
  have hu := (g.Y_mono h (right_mem_Icc.mpr zero_le_one) h.2).trans hv
  have he : threshold g p.1 p.2 ≤ v := by
    unfold threshold
    split
    · exact hu
    · exact (X_le_Y g h).trans hu
  simp only [q, ite_eq_left (lt_of_le_of_ne he hn)]

end Variation
end ProphetSeparation.WidthBarrier
