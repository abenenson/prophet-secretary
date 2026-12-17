module

public import ProphetSeparation.WidthBarrier.Existence.Marginal
public import ProphetSeparation.WidthBarrier.Existence.Down
public import ProphetSeparation.WidthBarrier.Existence.Insertion
public import ProphetSeparation.WidthBarrier.Existence.Tilt
public import ProphetSeparation.WidthBarrier.MaximumLaw
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stationarity and contact on the support

The theorem `stationary` collects the drift, sure-price and stream identities.
The differentiable online marginal must match both supporting slopes of the
benchmark marginal at every support price. Their equality rules out atoms.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Real MeasureTheory Set Filter Topology
namespace Variation

variable (o : Optimum)

lemma online_lower (g : RunningGame) : c_running * g.benchmark ≤ g.online := by
  rcases lt_or_ge 0 g.benchmark with h|h
  · exact (le_div_iff₀ h).mp (c_running_le g h)
  exact (mul_nonpos_of_nonneg_of_nonpos c_running_nonneg h).trans
    (g.Y_bounds (right_mem_Icc.mpr zero_le_one)).1

include o in
lemma ratio_positive : 0 < c_running := by
  have h := strictY o.drift_pos (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hp : 0 < o.g.online := (o.g.Y_bounds (left_mem_Icc.mpr zero_le_one)).1.trans_lt h
  rw [o.minimizes] at hp
  exact pos_of_mul_pos_left hp o.bench_pos.le

lemma optimal_move (m : Move o.g) {l : ℝ} (hl : m.benchLim l) :
    c_running * l ≤ response o.g m.a m.q := by
  unfold Move.benchLim at hl
  apply le_of_tendsto_of_tendsto (hl.const_mul c_running) (m.online_lim o.drift_pos)
  refine .of_forall fun n ↦ ?_
  dsimp only
  rw [← mul_div_assoc, mul_sub, o.minimizes]
  exact div_le_div_of_nonneg_right
    (sub_le_sub (online_lower (m.game n)) le_rfl) (m.pos n).le

lemma optimal_gain (m : Move o.g) (ha : m.a = 0) {l : ℝ} (hl : m.benchLim l) :
    c_running * l ≤ score o.g m.q := by
  have h := optimal_move o m hl
  rwa [ha, response_eq_score _ m.cont m.bound] at h

lemma drift_le (α : ℝ) (hα : |α| ≤ o.g.d) :
    c_running * α ≤ score o.g (fun _ ↦ 1) * α := by
  let s := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have ht : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 ≤ o.g.d + s n * α := by
    have hu : s n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    have hb := mul_le_of_le_one_left (abs_nonneg α) hu
    rw [← abs_of_pos (hs n), ← abs_mul] at hb
    linarith [(abs_le.mp (hb.trans hα)).1]
  let m : Move o.g := {
    game := fun n ↦ {o.g with d := o.g.d + s n * α, drift := hp n}
    step := s
    pos := hs
    small := ht
    a := 0
    price := by simp
    q := fun _ ↦ α
    cont := continuous_const
    gain := by intro n z _; simp only [streamGain]; ring
    C := o.g.d
    size := by simpa using o.g.drift
    bound := fun _ _ ↦ hα }
  have hl : m.benchLim α := by
    unfold Move.benchLim
    refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
    simp only [m, RunningGame.benchmark, add_sub_add_right_eq_sub, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (hs n).ne']
  have h := optimal_gain o m rfl hl
  simpa only [m, score, mul_one, intervalIntegral.integral_mul_const] using h

/-- Two-sided drift changes identify the total survival integral. -/
theorem drift_stationary : score o.g (fun _ ↦ 1) = c_running := by
  have h := drift_le o o.g.d (abs_of_pos o.drift_pos).le
  have k := drift_le o (-o.g.d) (by rw [abs_neg, abs_of_pos o.drift_pos])
  apply mul_right_cancel₀ o.drift_pos.ne'
  linarith

/-- Two-sided price changes identify the survival integral up to the sure crossing. -/
theorem price_stationary :
    (∫ x in (0:ℝ)..o.A, survives o.g (1-x) (1-x)) = c_running * SignCert.E o.g.rate 1 := by
  have aux (α : ℝ) (hα : |α| ≤ o.g.a) :
      c_running * (α * exp (-o.g.rate)) ≤
        (∫ x in (0:ℝ)..o.A, survives o.g (1-x) (1-x)) * α := by
    obtain ⟨m, ha, hq, hl⟩ := price_move o α hα
    have h := optimal_move o m hl
    rwa [ha, hq, response_price] at h
  have h := aux o.g.a (abs_of_nonneg o.g.price).le
  have k := aux (-o.g.a) (by rw [abs_neg, abs_of_nonneg o.g.price])
  apply mul_right_cancel₀ (sure_positive o).ne'
  rw [SignCert.E, mul_one]
  linarith

lemma mark_le {c : ℝ} (hc : o.g.a ≤ c) :
    c_running * priceGain o.g c ≤ marginal o.g c := by
  obtain ⟨m, ha, hq, hl⟩ := add_move o hc ((sure_positive o).trans_le hc)
  have h := optimal_gain o m ha hl
  rwa [hq] at h

lemma mark_total : (∫ c, marginal o.g c ∂o.g.Λ) ≤
    c_running * ∫ c, priceGain o.g c ∂o.g.Λ := by
  obtain ⟨m, ha, hq, hl⟩ := down_move o
  have h := optimal_gain o m ha hl
  rwa [hq, score_down, mul_neg, neg_le_neg_iff] at h

lemma price_int (g : RunningGame) (a b : ℝ) :
    IntervalIntegrable (fun z ↦ exp (-(g.Λ.real (Ioi z)))) volume a b := by
  rw [intervalIntegrable_iff']
  have hm : Measurable (fun z ↦ exp (-(g.Λ.real (Ioi z)))) :=
    (hazard_meas g measurable_id').neg.exp
  refine IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hm.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)

lemma price_cont (g : RunningGame) : Continuous (priceGain g) :=
  intervalIntegral.continuous_primitive (price_int g) g.a

lemma price_integrable : Integrable (priceGain o.g) o.g.Λ := by
  have hm : o.g.Λ.restrict (Icc o.g.a o.cap) = o.g.Λ :=
    Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [o.above, o.marks_le] with c hc hu
      exact ⟨hc.le, hu⟩)
  have h := (price_cont o.g).continuousOn.integrableOn_Icc
    (a := o.g.a) (b := o.cap) (μ := o.g.Λ)
  rwa [IntegrableOn, hm] at h

/-- A nonnegative discrepancy on all admissible prices vanishes on the support. -/
theorem contact {c : ℝ} (hc : c ∈ o.g.Λ.support) :
    o.g.a < c ∧ marginal o.g c = c_running * priceGain o.g c := by
  let f := fun x ↦ marginal o.g x - c_running * priceGain o.g x
  have hi : Integrable f o.g.Λ :=
    (marginal_int o).sub ((price_integrable o).const_mul _)
  have hn : 0 ≤ᵐ[o.g.Λ] f := o.above.mono fun _ h ↦ sub_nonneg.mpr (mark_le o h.le)
  have hz : (∫ x, f x ∂o.g.Λ) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn)
    unfold f
    rw [integral_sub (marginal_int o)
      ((price_integrable o).const_mul _), integral_const_mul, sub_nonpos]
    exact mark_total o
  have hf : Continuous f := (continuous_iff_continuousAt.mpr
    fun x ↦ (marginal_deriv o.g o.drift_pos x).continuousAt).sub
      (continuous_const.mul (price_cont o.g))
  have h : f c = 0 := Measure.support_subset_of_isClosed (isClosed_eq hf continuous_const)
    ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz) hc
  have he := sub_eq_zero.mp h
  refine ⟨?_, he⟩
  have hle : o.g.a ≤ c := Measure.support_subset_of_isClosed isClosed_Ici
    (o.above.mono fun _ h ↦ h.le) hc
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  exact (marginal_positive o).ne' (by simpa [priceGain] using he)

/-- Both choices of inclusion at the endpoint give supporting lines. -/
lemma price_line (g : RunningGame) {c : ℝ} {S : Set ℝ}
    (hl : Ioi c ⊆ S) (hr : S ⊆ Ici c) (y : ℝ) :
    priceGain g c + (y-c) * exp (-(g.Λ.real S)) ≤ priceGain g y := by
  unfold priceGain
  rw [← intervalIntegral.integral_add_adjacent_intervals (price_int g g.a c) (price_int g c y)]
  apply add_le_add le_rfl
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  rcases le_total c y with h|h
  · apply intervalIntegral.integral_mono_on_of_le_Ioo h intervalIntegrable_const (price_int g c y)
    intro z hz
    exact exp_le_exp.mpr (neg_le_neg (measureReal_mono ((Ioi_subset_Ioi hz.1.le).trans hl)))
  rw [intervalIntegral.integral_symm (a := y) (b := c),
    intervalIntegral.integral_symm (a := y) (b := c), neg_le_neg_iff]
  apply intervalIntegral.integral_mono_on_of_le_Ioo h (price_int g y c) intervalIntegrable_const
  intro z hz
  exact exp_le_exp.mpr (neg_le_neg (measureReal_mono
    (hr.trans (show Ici c ⊆ Ioi z from fun _ hw ↦ hz.2.trans_le hw))))

/-- Contact forces every supporting slope to be the online derivative. -/
lemma slope_at_contact {c : ℝ} (hc : c ∈ o.g.Λ.support) {S : Set ℝ}
    (hl : Ioi c ⊆ S) (hr : S ⊆ Ici c) :
    chance o.g c = c_running * exp (-(o.g.Λ.real S)) := by
  let k := c_running * exp (-(o.g.Λ.real S))
  obtain ⟨ha, he⟩ := contact o hc
  have hm : IsLocalMin (fun y ↦ marginal o.g y - (y-c)*k) c := by
    filter_upwards [lt_mem_nhds ha] with y hy
    have h := (mul_le_mul_of_nonneg_left (price_line o.g hl hr y)
      c_running_nonneg).trans (mark_le o (le_of_lt hy))
    dsimp only [k]
    rw [he]
    linarith
  have hd : HasDerivAt (fun y ↦ (y-c)*k) k c := by
    simpa using (((hasDerivAt_id' c).sub_const c).mul_const k)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero ((marginal_deriv o.g o.drift_pos c).sub hd))

/-- An atom would give distinct supporting slopes at the same contact price. -/
theorem atomless : NoAtoms o.g.Λ := by
  suffices NullSingletonClass o.g.Λ from atomless_of_positive o.g.Λ o.g.positive
  constructor
  intro c
  by_contra hn
  have hc : c ∈ o.g.Λ.support := by
    rw [Measure.mem_support_iff_forall]
    intro U hu
    exact (pos_iff_ne_zero.mpr hn).trans_le
      (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hu)))
  have e₁ := slope_at_contact o hc (S := Ioi c) Subset.rfl Ioi_subset_Ici_self
  have e₂ := slope_at_contact o hc (S := Ici c) Ioi_subset_Ici_self Subset.rfl
  have eq := neg_injective (exp_injective (mul_left_cancel₀ (ratio_positive o).ne'
    (e₂.symm.trans e₁)))
  apply hn
  rw [← measureReal_eq_zero_iff, ← Icc_self, ← Ici_sdiff_Ioi,
    measureReal_sdiff Ioi_subset_Ici_self measurableSet_Ioi, eq, sub_self]

/-- The two stationary equations hold at every support point. -/
theorem stationary :
    NoAtoms o.g.Λ ∧ 0 < c_running ∧ score o.g (fun _ ↦ 1) = c_running ∧
    (∫ x in (0:ℝ)..o.A, survives o.g (1-x) (1-x)) = c_running * SignCert.E o.g.rate 1 ∧
    ∀ c ∈ o.g.Λ.support, o.g.a < c ∧ marginal o.g c = c_running * priceGain o.g c ∧
      chance o.g c = c_running * Real.exp (-(o.g.Λ.real (Ioi c))) := by
  refine ⟨atomless o, ratio_positive o, drift_stationary o, price_stationary o, ?_⟩
  intro c hc
  exact ⟨(contact o hc).1, (contact o hc).2,
    slope_at_contact o hc Subset.rfl Ioi_subset_Ici_self⟩

end Variation
end ProphetSeparation.WidthBarrier
