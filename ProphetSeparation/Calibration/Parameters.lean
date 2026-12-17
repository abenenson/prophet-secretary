module

public import ProphetSeparation.Calibration.Differences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating the moment integrals along a parameter curve

The divided-difference identity gives a derivative as soon as the
three scalar parameters do. For the inverse crossing it also isolates
the unknown difference before taking a limit.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift

open Set

open intervalIntegral

variable (D : Drift) {p a w L z : ℝ}

open Filter
open scoped Topology

variable {t : ℝ}

theorem dslope_limit {X f : ℝ → ℝ} {y : ℝ} (hx : ContinuousAt X t)
    (hf : HasDerivAt f y (X t)) :
    Tendsto (fun i ↦ dslope f (X t) (X i)) (𝓝 t) (𝓝 y) := by
  have h := continuousAt_dslope_same.mpr hf.differentiableAt
  have he := h.tendsto.comp hx.tendsto
  rwa [dslope_same, hf.deriv] at he

theorem deriv_of_product {X A B : ℝ → ℝ} {u v : ℝ}
    (ha : Tendsto A (𝓝 t) (𝓝 u)) (hb : Tendsto B (𝓝 t) (𝓝 v)) (hv : v ≠ 0)
    (he : ∀ᶠ i in 𝓝 t, (X i - X t) * B i = (i - t) * A i) :
    HasDerivAt X (u / v) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply ((ha.div hb hv).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (hb.eventually_ne hv).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with i hi hbi hi'
  rw [Pi.div_apply, slope_def_field, div_eq_div_iff hbi (sub_ne_zero.mpr (show i ≠ t from hi')), hi, mul_comm]

theorem power_path {P A X f : ℝ → ℝ} {dp da dx : ℝ}
    (hp : 0 ≤ P t) (ha : 0 < A t) (hp' : ∀ᶠ i in 𝓝 t, 0 ≤ P i)
    (hP : HasDerivAt P dp t) (hA : HasDerivAt A da t) (hX : HasDerivAt X dx t)
    (hf : Continuous f) (m : ℕ) :
    HasDerivAt (fun i ↦ D.power (P i) (A i) f m (X i))
      (dx * (f (X t) * ((D.level (P t) (A t) (X t))⁻¹) ^ m) -
        da * (m * D.power (P t) (A t) f (m+1) (X t)) -
        dp * (m * D.power (P t) (A t) (fun z ↦ f z * D.T z) (m+1) (X t))) t := by
  have he {g : ℝ → ℝ} (hg : Continuous g) :=
    D.tendsto_exchange hp ha hP.continuousAt hA.continuousAt hX.continuousAt hp' hg m
  have hd := dslope_limit hX.continuousAt (D.power_deriv hp ha hf m (X t))
  have h₁ := hX.tendsto_slope.mul (hd.mono_left nhdsWithin_le_nhds)
  have h₂ := hA.tendsto_slope.mul ((he hf).mono_left nhdsWithin_le_nhds)
  have h₃ := hP.tendsto_slope.mul
    ((he (g := fun z ↦ f z * D.T z) (hf.mul D.T_cont)).mono_left nhdsWithin_le_nhds)
  rw [hasDerivAt_iff_tendsto_slope]
  apply ((h₁.sub h₂).sub h₃).congr'
  filter_upwards [hp'.filter_mono nhdsWithin_le_nhds,
    (hA.continuousAt.eventually (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds] with i hi hi'
  simp only [slope_def_field, D.power_difference hp ha hi hi' hf m (X t) (X i)]
  ring

theorem meet_initial_deriv (hp : 0 ≤ p) (ha : 0 < a) (w : ℝ) :
    HasDerivAt (fun b ↦ D.meet p b w) (D.terminal p a w * D.J p a (D.meet p a w)) a := by
  let X := fun b ↦ D.meet p b w
  have hx : ContinuousAt X a := D.tendsto_meet hp ha tendsto_const_nhds continuousAt_id
    tendsto_const_nhds (Eventually.of_forall fun _ ↦ hp)
  have hb := dslope_limit hx (D.run_deriv hp ha (X a))
  have hu := D.tendsto_exchange hp ha tendsto_const_nhds continuousAt_id hx
    (Eventually.of_forall fun _ ↦ hp) (continuous_const (y := (1 : ℝ))) 1
  rw [Nat.cast_one, one_mul, ← D.J_power] at hu
  rw [mul_comm, ← div_inv_eq_mul]
  refine deriv_of_product (X := X) hu hb (inv_ne_zero (D.level_pos hp ha _).ne') ?_
  filter_upwards [Ioi_mem_nhds ha] with b hb'
  have h := D.run_difference hp ha hp hb' (X a) (X b)
  rw [show D.run p a (X a) = w from D.run_meet hp ha w,
    show D.run p b (X b) = w from D.run_meet hp hb' w, sub_self, sub_self p, zero_mul,
    sub_zero] at h
  exact sub_eq_zero.mp h.symm

theorem power_initial_deriv (hp : 0 ≤ p) (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Continuous f) (m : ℕ) (w : ℝ) :
    HasDerivAt (fun b ↦ D.power p b f m (D.meet p b w))
      (D.terminal p a w * D.J p a (D.meet p a w) *
        (f (D.meet p a w) * ((D.terminal p a w)⁻¹) ^ m) -
        m * D.power p a f (m+1) (D.meet p a w)) a := by
  have h := D.power_path hp ha (Eventually.of_forall fun _ ↦ hp)
    (hasDerivAt_const a p) (hasDerivAt_id' a) (D.meet_initial_deriv hp ha w) hf m
  simpa only [one_mul, zero_mul, sub_zero, terminal] using h

theorem terminal_initial_deriv (hp : 0 ≤ p) (ha : 0 < a) (hw : 0 < w) :
    HasDerivAt (fun b ↦ D.terminal p b w)
      (1 + p * D.G (D.meet p a w) * D.terminal p a w * D.J p a (D.meet p a w)) a := by
  have h := ((D.T_deriv (D.meet_pos hp ha hw)).comp a (D.meet_initial_deriv hp ha w)).const_mul p
  convert (hasDerivAt_id' a).fun_add h using 1
  · rfl
  · ring

theorem J_initial_deriv (hp : 0 ≤ p) (ha : 0 < a) (w : ℝ) :
    HasDerivAt (fun b ↦ D.J p b (D.meet p b w))
      (D.J p a (D.meet p a w) / D.terminal p a w - 2 * D.K p a (D.meet p a w)) a := by
  have h := D.power_initial_deriv hp ha (continuous_const (y := (1 : ℝ))) 2 w
  simp only [← D.J_power, ← D.K_power, Nat.cast_ofNat, one_mul] at h
  have ht : 0 < D.terminal p a w := D.level_pos hp ha _
  convert h using 1
  field_simp

end ProphetSeparation.Calibration.Drift
