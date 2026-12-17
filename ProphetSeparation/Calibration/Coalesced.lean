module

public import ProphetSeparation.Calibration.Parameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Varying the mass at fixed terminal survival

The terminal constraint gives an exact relation between the two
unknown increments. Combining it with the score equation leaves a
strictly positive coefficient on the change in the crossing.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift

open Set

open intervalIntegral

variable (D : Drift) {p a w L z : ℝ}

open Filter
open scoped Topology

/-- Score crossing after shooting for a prescribed terminal survival. -/
def stop (p u w : ℝ) := D.meet p (D.start p u w) w

/-- Rate of change of the crossing with respect to prior probability. -/
def stopRate (p u w : ℝ) :=
  let a := D.start p u w
  let L := D.stop p u w
  (D.power p a D.T 2 L - D.T L * D.J p a L) /
    (u⁻¹ + p * D.G L * D.J p a L)

/-- Rate of change of the initial survival. -/
def startRate (p u w : ℝ) :=
  - D.T (D.stop p u w) - p * D.G (D.stop p u w) * D.stopRate p u w

variable {u : ℝ}

theorem stop_pos (hp : 0 ≤ p) (hu : 0 < u) (hw : 0 < w) : 0 < D.stop p u w :=
  D.meet_pos hp (D.start_pos hp hu hw.le) hw

theorem level_stop (hp : 0 ≤ p) (hu : 0 < u) (hw : 0 ≤ w) :
    D.level p (D.start p u w) (D.stop p u w) = u :=
  D.terminal_start hp hu hw

theorem run_stop (hp : 0 ≤ p) (hu : 0 < u) (hw : 0 ≤ w) :
    D.run p (D.start p u w) (D.stop p u w) = w :=
  D.run_meet hp (D.start_pos hp hu hw) w

theorem start_eq (hp : 0 ≤ p) (hu : 0 < u) (hw : 0 ≤ w) :
    D.start p u w = u - p * D.T (D.stop p u w) :=
  eq_sub_of_add_eq (D.level_stop hp hu hw)

theorem stopRate_pos_denom (hp : 0 ≤ p) (hu : 0 < u) (hw : 0 < w) :
    0 < u⁻¹ + p * D.G (D.stop p u w) * D.J p (D.start p u w) (D.stop p u w) := by
  have ht := (D.stop_pos hp hu hw).le
  exact add_pos_of_pos_of_nonneg (inv_pos.mpr hu)
    (mul_nonneg (mul_nonneg hp (D.bounds _ ht).1) (D.J_nonneg _ _ ht))

theorem stop_deriv (hp : 0 < p) (hu : 0 < u) (hw : 0 < w) :
    HasDerivAt (fun q ↦ D.stop q u w) (D.stopRate p u w) p := by
  let X := fun q ↦ D.stop q u w
  let A := fun q ↦ D.start q u w
  have hp' : ∀ᶠ q in 𝓝 p, 0 ≤ q := Ici_mem_nhds hp
  have hA : ContinuousAt A p := D.tendsto_start hp.le hu hw.le continuousAt_id
    tendsto_const_nhds tendsto_const_nhds hp' (Eventually.of_forall fun _ ↦ hw.le)
  have ha : 0 < A p := D.start_pos hp.le hu hw.le
  have hX : ContinuousAt X p :=
    D.tendsto_meet hp.le ha continuousAt_id hA tendsto_const_nhds hp'
  have he {f : ℝ → ℝ} (hf : Continuous f) :=
    D.tendsto_exchange hp.le ha continuousAt_id hA hX hp' hf 1
  have h₁ := he (continuous_const (y := (1 : ℝ)))
  have h₂ := he D.T_cont
  rw [Nat.cast_one, one_mul, ← D.J_power] at h₁
  rw [Nat.cast_one, one_mul] at h₂
  have hT := dslope_limit hX (D.T_deriv (D.stop_pos hp.le hu hw))
  have hR := dslope_limit hX (D.run_deriv hp.le ha (X p))
  rw [show D.level p (A p) (X p) = u from D.level_stop hp.le hu hw.le] at hR
  have hN := h₂.sub (h₁.const_mul (D.T (X p)))
  have hB := hR.add ((tendsto_id.mul hT).mul h₁)
  refine deriv_of_product (X := X) hN hB (D.stopRate_pos_denom hp.le hu hw).ne' ?_
  filter_upwards [hp'] with q hq
  have hb : 0 < A q := D.start_pos hq hu hw.le
  have hd := D.run_difference hp.le ha hq hb (X p) (X q)
  rw [show D.run q (A q) (X q) = w from D.run_stop hq hu hw.le,
    show D.run p (A p) (X p) = w from D.run_stop hp.le hu hw.le, sub_self] at hd
  have ht : A q - A p = -(q - p) * D.T (X p) -
      q * ((X q - X p) * dslope D.T (X p) (X q)) := by
    rw [← smul_eq_mul (X q - X p), sub_smul_dslope]
    change D.start q u w - D.start p u w = _
    rw [D.start_eq hq hu hw.le, D.start_eq hp.le hu hw.le]
    unfold X
    ring
  rw [ht] at hd
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
  linarith only [hd]

theorem start_deriv (hp : 0 < p) (hu : 0 < u) (hw : 0 < w) :
    HasDerivAt (fun q ↦ D.start q u w) (D.startRate p u w) p := by
  have ht := (D.T_deriv (D.stop_pos hp.le hu hw)).comp p (D.stop_deriv hp hu hw)
  have hd := ((hasDerivAt_id' p).fun_mul ht).const_sub u
  have he : HasDerivAt (fun q ↦ u - q * D.T (D.stop q u w)) (D.startRate p u w) p := by
    convert hd using 1
    · rfl
    unfold startRate
    simp only [Function.comp_apply]
    ring
  apply he.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hp] with q hq using D.start_eq hq hu hw.le

theorem power_shift (hp : 0 ≤ p) (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f)
    (m : ℕ) (L : ℝ) :
    p * D.power p a (fun z ↦ f z * D.T z) (m+1) L =
      D.power p a f m L - a * D.power p a f (m+1) L := by
  have hi := D.inv_cont hp ha
  unfold power
  rw [← integral_const_mul p, ← integral_const_mul a,
    ← integral_sub (f := fun z ↦ f z * ((D.level p a z)⁻¹) ^ m)
      (g := fun z ↦ a * (f z * ((D.level p a z)⁻¹) ^ (m+1)))
      ((hf.mul (hi.pow m)).intervalIntegrable _ _)
      (((hf.mul (hi.pow (m+1))).intervalIntegrable _ _).const_mul _)]
  apply integral_congr
  intro z _
  dsimp only
  have ht := D.level_pos hp ha z
  rw [pow_succ]
  field_simp
  unfold level
  ring

theorem T_moment (hp : 0 ≤ p) (hu : 0 < u) (hw : 0 ≤ w) :
    let a := D.start p u w
    let L := D.stop p u w
    p * D.power p a D.T 2 L = w - a * D.J p a L := by
  have ht := D.power_shift hp (D.start_pos hp hu hw)
    (continuous_const (y := (1 : ℝ))) 1 (D.stop p u w)
  simpa only [one_mul, D.power_one, ← D.J_power, D.run_stop hp hu hw] using ht

end ProphetSeparation.Calibration.Drift
