module

public import ProphetSeparation.WidthBarrier.Existence.Survival
public import ProphetSeparation.WidthBarrier.Existence.Optimizer
public import ProphetSeparation.WidthBarrier.Existence.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating against survival along a trajectory

The identity `kernel_integral` applies to both threshold equations. The limit
`Move.corr_lim` handles movement of the threshold at each non-atomic price,
without a global assumption on atoms.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Real MeasureTheory Set Filter Topology
namespace Variation

variable (g : RunningGame) {f : ℝ → ℝ}

/-- Rate of stream marks strictly above the threshold at remaining time `t`. -/
def hazard (f : ℝ → ℝ) (t : ℝ) := g.Λ.real (Ioi (f t))

lemma hazard_meas (hf : Measurable f) : Measurable (hazard g f) := by
  have hm : Antitone (fun x ↦ g.Λ.real (Ioi x)) :=
    fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  exact hm.measurable.comp hf

lemma hazard_bounds (f : ℝ → ℝ) (t : ℝ) : hazard g f t ∈ Icc 0 g.rate :=
  ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩

lemma hazard_int (hf : Measurable f) (a b : ℝ) :
    IntervalIntegrable (hazard g f) volume a b := by
  rw [intervalIntegrable_iff']
  refine IntegrableOn.of_bound isCompact_uIcc.measure_lt_top
    (hazard_meas g hf).aestronglyMeasurable g.rate (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (hazard_bounds g f t).1]
  exact (hazard_bounds g f t).2

lemma tail_right (x : ℝ) : ContinuousWithinAt (fun r ↦ g.Λ.real (Ioi r)) (Ici x) x := by
  let q (z : ℝ) := (Ioi z).indicator (fun _ ↦ (1:ℝ))
  have he : ∀ z, g.Λ.real (Ioi z) = ∫ c, q z c ∂g.Λ := by
    intro z
    unfold q
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one]
  simp_rw [ContinuousWithinAt, he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (.of_forall fun z ↦ (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable)
    (.of_forall fun z ↦ ae_of_all _ fun c ↦ ?_) (integrable_const _) (ae_of_all _ fun c ↦ ?_)
  · unfold q
    simp only [indicator, mem_Ioi]
    split <;> simp
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : x < c
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with y hy
      simp [q, h, show y < c from hy]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp [q, h, not_lt_of_ge ((le_of_not_gt h).trans hy)]

lemma kernel_cont (hf : Measurable f) (u : ℝ) :
    Continuous (fun h ↦ pathSurvival g f h u) := by
  have h := intervalIntegral.continuous_primitive (hazard_int g hf) u
  convert h.rexp using 1
  ext x
  simp only [pathSurvival, hazard, intervalIntegral.integral_symm (a := x) (b := u)]

lemma kernel_deriv (hf : Measurable f) (hc : ContinuousOn f (Icc 0 1))
    (hm : MonotoneOn f (Icc 0 1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    HasDerivWithinAt (fun h ↦ pathSurvival g f h u)
      (pathSurvival g f t u * hazard g f t) (Ioi t) t := by
  have hr : ContinuousWithinAt (hazard g f) (Ioi t) t := by
    have hc' := (hc.continuousAt (Icc_mem_nhds ht.1 ht.2)).continuousWithinAt (s := Ioi t)
    apply (tail_right g (f t)).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨hc', ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      with y hy hy'
    exact hm (Ioo_subset_Icc_self ht) hy' (le_of_lt hy)
  have hd := intervalIntegral.integral_hasDerivWithinAt_left (s := Ici t) (hazard_int g hf t u)
    (hazard_meas g hf).stronglyMeasurable.stronglyMeasurableAtFilter hr
  simpa only [pathSurvival, hazard, Pi.neg_apply, neg_neg] using
    hd.neg.exp.mono Ioi_subset_Ici_self

/-- Integrating factor identity on either status path. -/
theorem kernel_integral (hf : Measurable f) (hc : ContinuousOn f (Icc 0 1))
    (hm : MonotoneOn f (Icc 0 1)) {z dz : ℝ → ℝ}
    (hz : z 0 = 0) (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt z (dz t) (Icc 0 1) t)
    (hdz : ContinuousOn dz (Icc 0 1)) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..u, pathSurvival g f t u * (dz t + hazard g f t * z t)) = z u := by
  have sub : Icc 0 u ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hu.2
  have cz : ContinuousOn z (Icc 0 1) := fun t ht ↦ (hd t ht).continuousWithinAt
  have h := (kernel_cont g hf u).continuousOn.mul (cz.mono sub)
  convert intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1 h
    (f' := fun t ↦ pathSurvival g f t u * (dz t + hazard g f t * z t)) ?_ ?_ using 1
  · simp [pathSurvival, hz]
  · intro t ht
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, ht.2.trans_le hu.2⟩
    have hdz' := (hd t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    convert (kernel_deriv g hf hc hm ht' u).mul hdz'.hasDerivWithinAt using 1
    ring
  · apply IntervalIntegrable.continuousOn_mul _ (kernel_cont g hf u).continuousOn
    refine ((hdz.mono sub).intervalIntegrable_of_Icc hu.1).add
      ((hazard_int g hf 0 u).mul_continuousOn ?_)
    rw [uIcc_of_le hu.1]
    exact cz.mono sub

lemma kernel_bounds (f : ℝ → ℝ) {t u : ℝ} (ht : t ≤ u) :
    pathSurvival g f t u ∈ Ioc 0 1 :=
  ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr
    (intervalIntegral.integral_nonneg ht fun _ _ ↦ measureReal_nonneg))⟩

lemma ae_no_tie (h : InjOn f (Icc 0 1)) (x : ℝ) :
    ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) 1 → f t ≠ x := by
  have hs : (Icc (0:ℝ) 1 ∩ f ⁻¹' {x}).Subsingleton :=
    fun _ hu _ hv ↦ h hu.1 hv.1 ((show f _ = x from hu.2).trans
      (show f _ = x from hv.2).symm)
  filter_upwards [hs.countable.ae_notMem volume] with t ht
  exact fun hm e ↦ ht ⟨hm, e⟩

lemma ae_no_atom (h : InjOn f (Icc 0 1)) :
    ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) 1 → g.Λ {f t} = 0 := by
  have hs : Set.Countable {x | 0 < g.Λ {x}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ measurableSet_singleton _)
      (fun _ _ e ↦ disjoint_singleton.mpr e)
  filter_upwards [(ae_ball_iff hs).mpr fun x _ ↦ ae_no_tie h x] with t ht
  intro hm
  exact nonpos_iff_eq_zero.mp (le_of_not_gt fun e ↦ ht (f t) e hm rfl)

variable {g}

/-- A sequence of admissible perturbations with fixed directions for the sure price and
stream gain. The gain direction is bounded uniformly on nonnegative thresholds. -/
structure Move (g : RunningGame) where
  game : ℕ → RunningGame
  step : ℕ → ℝ
  pos : ∀ n, 0 < step n
  small : Tendsto step atTop (𝓝 0)
  a : ℝ
  price : ∀ n, (game n).a = g.a + step n * a
  q : ℝ → ℝ
  cont : Continuous q
  gain : ∀ n z, 0 ≤ z → streamGain (game n) z = streamGain g z + step n * q z
  C : ℝ
  size : |a| ≤ C
  bound : ∀ z, 0 ≤ z → |q z| ≤ C

namespace Move

variable (m : Move g)

lemma nonneg : 0 ≤ m.C := (abs_nonneg _).trans m.size

lemma distance (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |(m.game n).X t - g.X t| ≤ m.step n * (2*m.C) ∧
    |(m.game n).Y t - g.Y t| ≤ m.step n * (2*m.C) := by
  have he := mul_nonneg (m.pos n).le m.nonneg
  have h := trajectories_bound (m.game n) g he (by
    rw [m.price, add_sub_cancel_left, abs_mul, abs_of_pos (m.pos n)]
    exact mul_le_mul_of_nonneg_left m.size (m.pos n).le) (fun z hz ↦ by
    rw [m.gain n z hz, add_sub_cancel_left, abs_mul, abs_of_pos (m.pos n)]
    exact mul_le_mul_of_nonneg_left (m.bound z hz) (m.pos n).le) ht
  constructor
  · exact h.1.trans ((mul_le_of_le_one_right he ht.2).trans (by nlinarith))
  · exact h.2.trans_eq (by ring)

/-- Price contribution with the old hazard added on the left of the equation. -/
def corr (n : ℕ) (y x : ℝ) :=
  (streamGain (m.game n) y - streamGain g x + g.Λ.real (Ioi x) * (y-x)) / m.step n

lemma corr_bound (n : ℕ) {y x : ℝ} (hy : 0 ≤ y) (hd : |y-x| ≤ m.step n * (2*m.C)) :
    |m.corr n y x| ≤ m.C + 4 * g.rate * m.C := by
  rw [corr, m.gain _ _ hy, abs_div, abs_of_pos (m.pos n), div_le_iff₀ (m.pos n),
    show streamGain g y + m.step n * m.q y - streamGain g x =
      (streamGain g y - streamGain g x) + m.step n * m.q y by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul, abs_of_pos (m.pos n), abs_mul, abs_of_nonneg measureReal_nonneg]
  have hr : g.Λ.real (Ioi x) ≤ g.rate := measureReal_mono (subset_univ _)
  nlinarith [mul_le_mul_of_nonneg_left (m.bound y hy) (m.pos n).le,
    (gain_lip g y x).trans (mul_le_mul_of_nonneg_left hd g.rate_nonneg),
    mul_le_mul hr hd (abs_nonneg _) g.rate_nonneg]

lemma near {y : ℕ → ℝ} {x : ℝ} (hd : ∀ n, |y n-x| ≤ m.step n * (2*m.C)) :
    Tendsto y atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ ↦ abs_nonneg _) hd (by simpa using m.small.mul_const (2*m.C))

/-- After correcting for the old hazard, the gain quotient tends to the forcing term. -/
lemma corr_lim {y : ℕ → ℝ} {x : ℝ} (hy : ∀ n, 0 ≤ y n)
    (hd : ∀ n, |y n-x| ≤ m.step n * (2*m.C)) (hx : g.Λ {x} = 0) :
    Tendsto (fun n ↦ m.corr n (y n) x) atTop (𝓝 (m.q x)) := by
  let r (n : ℕ) (c : ℝ) := (max (c-y n) 0 - max (c-x) 0 +
    (Ioi x).indicator (fun _ ↦ y n-x) c) / m.step n
  have ht := m.near hd
  have hr (n : ℕ) : Integrable (r n) g.Λ :=
    (((stream_excess_integrable g _).sub (stream_excess_integrable g _)).add
      ((integrable_const _).indicator measurableSet_Ioi)).div_const _
  have hl : Tendsto (fun n ↦ ∫ c, r n c ∂g.Λ) atTop (𝓝 (∫ _c, (0:ℝ) ∂g.Λ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 4*m.C)
      (fun n ↦ (hr n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun c ↦ ?_) ?_
    · have he := abs_max_sub_max_le_abs (c-y n) (c-x) 0
      rw [sub_sub_sub_cancel_left, abs_sub_comm x] at he
      have hi : |(Ioi x).indicator (fun _ ↦ y n-x) c| ≤ |y n-x| := by
        unfold indicator
        split
        · exact le_rfl
        · simp
      unfold r
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (m.pos n), div_le_iff₀ (m.pos n)]
      exact (abs_add_le _ _).trans ((add_le_add (he.trans (hd n)) (hi.trans (hd n))).trans_eq
        (by ring))
    · filter_upwards [show ∀ᵐ c ∂g.Λ, c ≠ x by simpa [ae_iff] using hx] with c hc
      refine tendsto_const_nhds.congr' ?_
      rcases hc.lt_or_gt with h | h
      · filter_upwards [ht.eventually (lt_mem_nhds h)] with n hn
        simp [r, max_eq_right (sub_nonpos.mpr (le_of_lt hn)),
          max_eq_right (sub_nonpos.mpr h.le), not_lt.mpr h.le]
      · filter_upwards [ht.eventually (gt_mem_nhds h)] with n hn
        simp only [r, max_eq_left (sub_nonneg.mpr (le_of_lt hn)),
          max_eq_left (sub_nonneg.mpr h.le), indicator_of_mem (mem_Ioi.mpr h)]
        ring
  rw [integral_zero] at hl
  have hh := (m.cont.continuousAt.tendsto.comp ht).add hl
  rw [add_zero] at hh
  refine hh.congr' ?_
  · refine .of_forall fun n ↦ ?_
    dsimp only [Function.comp_apply, r]
    rw [corr, m.gain n _ (hy n), integral_div,
      integral_add (f := fun c ↦ max (c-y n) 0 - max (c-x) 0)
        ((stream_excess_integrable g (y n)).sub (stream_excess_integrable g x))
        ((integrable_const (y n-x)).indicator (measurableSet_Ioi (a := x))),
      integral_sub (stream_excess_integrable g (y n)) (stream_excess_integrable g x),
      integral_indicator_const _ measurableSet_Ioi, smul_eq_mul]
    unfold streamGain
    field_simp [(m.pos n).ne']
    ring

end Move
end Variation
end ProphetSeparation.WidthBarrier
