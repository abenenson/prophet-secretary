module

public import ProphetSeparation.WidthBarrier.Existence.TiltDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided variation of the sure price

Trimming puts all marks strictly above the sure price. Thus the strict
tail is continuous there, even when the law still has atoms elsewhere.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open Real Set MeasureTheory Filter Topology

namespace Variation
variable (o : Optimum)
private theorem tail_const {x : ℝ} (hx : x ≤ o.g.a) :
    o.g.Λ.real (Ioi x) = o.g.rate := by
  have he : o.g.Λ (Ioi x) = o.g.Λ univ := measure_congr (by
    filter_upwards [o.above] with c hc
    exact ⟨fun _ ↦ mem_univ _,fun _ ↦ hx.trans_lt hc⟩)
  rw [Measure.real, he]; rfl

private theorem sure_cont :
    ContinuousAt (fun x ↦ o.g.Λ.real (Ioi x)) o.g.a := by
  apply continuousAt_iff_continuous_left_right.mpr
  refine ⟨?_,tail_right o.g _⟩
  apply (continuousWithinAt_const (b := o.g.rate)).congr
  · exact fun x hx ↦ tail_const o hx
  · exact tail_const o le_rfl

private theorem price_deriv :
    HasDerivAt (priceGain o.g) (exp (-o.g.rate)) o.g.a := by
  have hm : Measurable (fun z ↦ exp (-(o.g.Λ.real (Ioi z)))) :=
    (hazard_meas o.g measurable_id').neg.exp
  have e := intervalIntegral.integral_hasDerivAt_right (a := o.g.a)
    (IntervalIntegrable.refl) hm.stronglyMeasurable.stronglyMeasurableAtFilter
      (sure_cont o).neg.rexp
  rw [tail_const o le_rfl] at e
  exact e

private theorem price_change (s : ℝ) (hs : 0 ≤ s) :
    ({o.g with a := s, price := hs} : RunningGame).benchmark - o.g.benchmark =
      priceGain o.g s := by
  let f := fun z ↦ exp (-(o.g.Λ.real (Ioi z)))
  have hm : Measurable f := (hazard_meas o.g measurable_id').neg.exp
  have hi : IntervalIntegrable f volume o.g.a s := by
    rw [intervalIntegrable_iff']
    apply IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hm.aestronglyMeasurable 1
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)
  have h := intervalIntegral.integral_Ioi_sub_Ioi' o.g.benchmark_integrable
    ({o.g with a := s, price := hs} : RunningGame).benchmark_integrable
  change (∫ z in Ioi o.g.a, 1-f z) - (∫ z in Ioi s, 1-f z) =
    ∫ z in o.g.a..s, 1-f z at h
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul] at h
  change o.g.d + s + (∫ z in Ioi s, 1-f z) -
    (o.g.d + o.g.a + ∫ z in Ioi o.g.a, 1-f z) = ∫ z in o.g.a..s, f z
  linarith

/-- Test either sign of the sure-price variation, leaving the stream fixed. -/
theorem price_move (α : ℝ) (hα : |α| ≤ o.g.a) :
    ∃ m : Move o.g, m.a = α ∧ m.q = (fun _ ↦ 0) ∧
      m.benchLim (α * exp (-o.g.rate)) := by
  let s := fun n : ℕ ↦ 1/((n:ℝ)+1)
  have hs (n) : 0 < s n := by unfold s; positivity
  have ht : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let p := fun r : ℝ ↦ o.g.a + r*α
  have hp (n) : 0 ≤ p (s n) := by
    have hu : s n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    have hb := mul_le_of_le_one_left (abs_nonneg α) hu
    rw [← abs_of_pos (hs n), ← abs_mul] at hb
    unfold p
    linarith [(abs_le.mp (hb.trans hα)).1]
  let m : Move o.g := {
    game := fun n ↦ {o.g with a := p (s n), price := hp n}
    step := s
    pos := hs
    small := ht
    a := α
    price := fun _ ↦ rfl
    q := fun _ ↦ 0
    cont := continuous_const
    gain := fun _ _ _ ↦ by rw [mul_zero, add_zero]; rfl
    C := o.g.a
    size := hα
    bound := fun _ _ ↦ by simpa only [abs_zero] using o.g.price }
  refine ⟨m,rfl,rfl,?_⟩
  have hp₀ : p 0 = o.g.a := by simp [p]
  have hd : HasDerivAt p α 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const α).const_add o.g.a)
  have hc : HasDerivAt (fun r ↦ priceGain o.g (p r)) (α * exp (-o.g.rate)) 0 := by
    simpa only [Function.comp_def, mul_comm α] using
      ((show HasDerivAt (priceGain o.g) (exp (-o.g.rate)) (p 0) by
        rw [hp₀]; exact price_deriv o).comp 0 hd)
  have hst : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall hs⟩
  refine (hc.tendsto_slope_zero_right.comp hst).congr' (.of_forall fun n ↦ ?_)
  rw [Function.comp_apply,zero_add,hp₀,smul_eq_mul]
  change _ = (({o.g with a := p (s n), price := hp n} : RunningGame).benchmark -
    o.g.benchmark) / s n
  rw [price_change, show priceGain o.g o.g.a = 0 by simp [priceGain],
    sub_zero,div_eq_mul_inv,mul_comm]

end Variation

end ProphetSeparation.WidthBarrier
