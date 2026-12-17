module

public import ProphetSeparation.Calibration.Coalesced
public import ProphetSeparation.Calibration.Payment
public import ProphetSeparation.Calibration.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The derivative of a constant-mass payment

At a prescribed terminal survival, integration by parts cancels
the moving endpoint. Differentiation then gives the marginal
formula in terms of the second reciprocal moment.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift

open Set

open intervalIntegral

variable (D : Drift) {p a w L z : ℝ}

open Filter
open scoped Topology

variable {u : ℝ} {C : ℝ → ℝ}

theorem stop_le (hp : 0 ≤ p) (hu : u ∈ Ioc (0 : ℝ) 1) (hw : 0 < w) :
    D.stop p u w ≤ w := by
  have ha := D.start_pos hp hu.1 hw.le
  have hi : (∫ _ in (0 : ℝ)..D.stop p u w, (1 : ℝ)) ≤
      D.run p (D.start p u w) (D.stop p u w) := by
    refine integral_mono_on (D.stop_pos hp hu.1 hw).le intervalIntegrable_const
      ((D.inv_cont hp ha).intervalIntegrable _ _) ?_
    intro x hx
    exact (one_le_inv₀ (D.level_pos hp ha x)).mpr
      ((D.level_mono hp _ hx.2).trans ((D.level_stop hp hu.1 hw.le).trans_le hu.2))
  simpa [D.run_stop hp hu.1 hw.le] using hi

theorem payment_eq (hp : 0 ≤ p) (hu : u ∈ Ioc (0 : ℝ) 1) (hw : w ∈ Ioc (0 : ℝ) 1)
    (hc : Continuous C) :
    D.payment C p u w = p * D.power p (D.start p u w) (areaTo C) 1 (D.stop p u w) := by
  let a := D.start p u w
  let L := D.stop p u w
  let f := fun z ↦ C z * max (w - D.run p a z) 0
  have ha : 0 < a := D.start_pos hp hu.1 hw.1.le
  have hl : 0 < L := D.stop_pos hp hu.1 hw.1
  have ht : L ≤ 1 := (D.stop_le hp hu hw.1).trans hw.2
  have hr : D.run p a L = w := D.run_stop hp hu.1 hw.1.le
  have hf : Continuous f := hc.mul ((continuous_const.sub (D.run_cont hp ha)).max continuous_const)
  have h₁ : (∫ z in L..1, f z) = 0 := by
    rw [← integral_zero (a := L) (b := 1) (μ := MeasureTheory.volume)]
    apply integral_congr
    rw [uIcc_of_le ht]
    intro z hz
    have h := hr.ge.trans ((D.run_strict hp ha).monotone hz.1)
    simp only [f, max_eq_right (sub_nonpos.mpr h), mul_zero]
  have h₂ : (∫ z in (0 : ℝ)..L, f z) =
      ∫ z in (0 : ℝ)..L, w * C z - C z * D.run p a z := by
    apply integral_congr
    rw [uIcc_of_le hl.le]
    intro z hz
    have h := ((D.run_strict hp ha).monotone hz.2).trans_eq hr
    simp only [f, max_eq_left (sub_nonneg.mpr h)]
    ring
  have h₃ : (∫ z in (0 : ℝ)..L, C z * D.run p a z) =
      areaTo C L * w - D.power p a (areaTo C) 1 L := by
    rw [← hr]
    simpa only [power, pow_one] using! areaTo_parts hc (D.inv_cont hp ha) L
  change p * (∫ z in (0 : ℝ)..1, f z) = _
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 L)
    (hf.intervalIntegrable L 1), h₁, add_zero, h₂,
    integral_sub (f := fun z ↦ w * C z) (g := fun z ↦ C z * D.run p a z)
      ((hc.intervalIntegrable _ _).const_mul _) ((hc.mul (D.run_cont hp ha)).intervalIntegrable _ _),
    integral_const_mul, h₃]
  change p * (w * areaTo C L - _) = p * D.power p a (areaTo C) 1 L
  ring

theorem payment_cont (hu : u ∈ Ioc (0 : ℝ) 1) (hw : w ∈ Ioc (0 : ℝ) 1)
    (hc : Continuous C) : ContinuousOn (fun q ↦ D.payment C q u w) (Ici 0) := by
  apply ContinuousOn.congr (f := fun q ↦
    q * D.power q (D.start q u w) (areaTo C) 1 (D.stop q u w)) _ (fun _ h ↦ D.payment_eq h hu hw hc)
  intro q hq
  have hf : ∀ᶠ i in 𝓝[Ici 0] q, 0 ≤ i := self_mem_nhdsWithin
  have ha := D.start_pos hq hu.1 hw.1.le
  have hA := D.tendsto_start hq hu.1 hw.1.le continuousWithinAt_id tendsto_const_nhds
    tendsto_const_nhds hf (Eventually.of_forall fun _ ↦ hw.1.le)
  have hX := D.tendsto_meet (w := w) hq ha continuousWithinAt_id hA tendsto_const_nhds hf
  exact Tendsto.mul continuousWithinAt_id (D.tendsto_power hq ha continuousWithinAt_id hA hX
    hf (areaTo_cont hc) 1)

theorem stop_balance (hp : 0 ≤ p) (hu : 0 < u) (hw : 0 < w) :
    let a := D.start p u w
    let L := D.stop p u w
    p * D.stopRate p u w * (u⁻¹ + p * D.G L * D.J p a L) = w - u * D.J p a L := by
  dsimp only
  rw [mul_assoc]
  have hd := D.stopRate_pos_denom hp hu hw
  unfold stopRate
  dsimp only
  rw [div_mul_cancel₀ _ hd.ne']
  have he := D.T_moment hp hu hw.le
  have hl := D.start_eq hp hu hw.le
  dsimp only at he
  linarith only [he, congrArg (fun y ↦ y * D.J p (D.start p u w) (D.stop p u w)) hl]

theorem start_factor (hp : 0 ≤ p) (hu : 0 < u) (hw : 0 < w) :
    D.start p u w - p * D.startRate p u w = D.factor p (D.start p u w) w := by
  let a := D.start p u w
  let L := D.stop p u w
  have h := D.stop_balance hp hu hw
  have h₁ : 0 < 1 + p * D.G L * u * D.J p a L := by
    have hx : 0 < L := D.stop_pos hp hu hw
    have := (D.bounds _ hx.le).1
    have := D.J_nonneg p a hx.le
    positivity
  have ht : a + p * D.T L = u := D.level_stop hp hu hw.le
  rw [factor, D.terminal_start hp hu hw.le]
  change a - p * (-D.T L - p * D.G L * D.stopRate p u w) =
    u * (1 + p * D.G L * w) / (1 + p * D.G L * u * D.J p a L)
  rw [eq_div_iff h₁.ne', show a - p * (-D.T L - p * D.G L * D.stopRate p u w) =
      u + p * D.G L * (p * D.stopRate p u w) by linarith only [ht]]
  change p * D.stopRate p u w * (u⁻¹ + p * D.G L * D.J p a L) = w - u * D.J p a L at h
  field_simp at h
  linarith only [congrArg (fun y ↦ (p * D.G L) * y) h]

theorem stop_factor (hp : 0 ≤ p) (hu : 0 < u) (hw : 0 < w) :
    p * D.stopRate p u w * u⁻¹ =
      w - D.factor p (D.start p u w) w * D.J p (D.start p u w) (D.stop p u w) := by
  rw [← D.start_factor hp hu hw, startRate]
  have h := D.stop_balance hp hu hw
  dsimp only at h
  linarith only [h, congrArg (fun y ↦ y * D.J p (D.start p u w) (D.stop p u w))
    (D.start_eq hp hu hw.le)]

/-- Exact marginal payment for increasing the prior mass. -/
theorem payment_deriv (hp : 0 < p) (hu : u ∈ Ioc (0 : ℝ) 1) (hw : w ∈ Ioc (0 : ℝ) 1)
    (hc : Continuous C) :
    HasDerivAt (fun q ↦ D.payment C q u w) (D.marginal C p (D.start p u w) w) p := by
  have ha := D.start_pos hp.le hu.1 hw.1.le
  have hd := D.power_path (P := id) (A := fun q ↦ D.start q u w) (X := fun q ↦ D.stop q u w)
    (t := p) hp.le ha (Ici_mem_nhds hp)
    (hasDerivAt_id' p) (D.start_deriv hp hu.1 hw.1) (D.stop_deriv hp hu.1 hw.1) (areaTo_cont hc) 1
  have ht := (hasDerivAt_id' p).fun_mul hd
  simp only [id_eq, Nat.cast_one, one_mul, pow_one, D.level_stop hp.le hu.1 hw.1.le] at ht
  have he : HasDerivAt
      (fun q ↦ q * D.power q (D.start q u w) (areaTo C) 1 (D.stop q u w))
      (D.marginal C p (D.start p u w) w) p := by
    convert ht using 1
    rw [marginal, D.J_parts hp.le ha hc]
    have hs := D.power_shift hp.le ha (areaTo_cont hc) 1 (D.stop p u w)
    have h₁ := D.start_factor hp.le hu.1 hw.1
    have h₂ := D.stop_factor hp.le hu.1 hw.1
    have h₃ := congrArg (fun y ↦ areaTo C (D.stop p u w) * y) h₂
    have h₄ := congrArg (fun y ↦ D.power p (D.start p u w) (areaTo C) 2 (D.stop p u w) * y) h₁
    unfold stop at *
    linarith only [hs, h₃, h₄]
  apply he.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hp] with q hq using D.payment_eq hq hu hw hc

end ProphetSeparation.Calibration.Drift
