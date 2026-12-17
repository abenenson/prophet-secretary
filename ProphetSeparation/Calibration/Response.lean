module

public import ProphetSeparation.Calibration.Tariff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The response of the weighted prefix moments

The derivative of twice the cubic moment minus a multiple of
the quadratic moment decreases until its sign changes. From then on
the endpoint bound controls every remaining prefix.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift

open Set

open intervalIntegral

variable (D : Drift) {p a w L z : ℝ}

/-- Linear combination occurring when differentiating the initial arc bound. -/
def response (p a e z : ℝ) := 2 * D.K p a z - e * D.J p a z

/-- Derivative of the moment combination. -/
def responseRate (p a e z : ℝ) :=
  (2 * (D.level p a z)⁻¹ - e) * ((D.level p a z)⁻¹) ^ 2

variable {e : ℝ}

theorem response_zero (p a e : ℝ) : D.response p a e 0 = 0 := by
  simp [response, J, K, areaTo_zero]

theorem response_deriv (hp : 0 ≤ p) (ha : 0 < a) (e z : ℝ) :
    HasDerivAt (D.response p a e) (D.responseRate p a e z) z := by
  convert ((D.K_deriv hp ha z).const_mul 2).fun_sub ((D.J_deriv hp ha z).const_mul e) using 1
  · rfl
  unfold responseRate
  ring

theorem response_prefix (hp : 0 ≤ p) (ha : 0 < a) (hl : 0 ≤ D.response p a e L)
    (hz : z ∈ Ioc (0 : ℝ) L) : z * D.responseRate p a e z ≤ D.response p a e z := by
  have hd := D.response_deriv hp ha e
  have hc : Continuous (D.response p a e) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hm : Antitone (fun x ↦ (D.level p a x)⁻¹) :=
    fun x _ h ↦ inv_anti₀ (D.level_pos hp ha x) (D.level_mono hp a h)
  rcases le_total e (2 * (D.level p a z)⁻¹) with he | he
  · obtain ⟨x, hx, ht⟩ := exists_hasDerivAt_eq_slope _ _ hz.1 hc.continuousOn
      (fun x _ ↦ hd x)
    have hr : D.responseRate p a e z ≤ D.responseRate p a e x := by
      have h := hm hx.2.le
      have ht := inv_pos.mpr (D.level_pos hp ha z)
      have h₀ : 0 ≤ 2 * (D.level p a x)⁻¹ - e := by linarith only [h, he]
      unfold responseRate
      gcongr
    refine (mul_le_mul_of_nonneg_left hr hz.1.le).trans_eq ?_
    rw [ht, D.response_zero, sub_zero, sub_zero, mul_div_cancel₀ _ hz.1.ne']
  · have h₀ (x : ℝ) (hx : z ≤ x) : D.responseRate p a e x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (hm hx) (by norm_num : (0 : ℝ) ≤ 2)).trans he))
        (sq_nonneg _)
    refine (mul_nonpos_of_nonneg_of_nonpos hz.1.le (h₀ z le_rfl)).trans (hl.trans ?_)
    rcases hz.2.eq_or_lt with rfl | h
    · exact le_rfl
    obtain ⟨x, hx, ht⟩ := exists_hasDerivAt_eq_slope _ _ h hc.continuousOn (fun x _ ↦ hd x)
    have hu := h₀ x hx.1.le
    rw [ht, div_le_iff₀ (sub_pos.mpr h), zero_mul] at hu
    exact sub_nonpos.mp hu

theorem response_integral (hp : 0 ≤ p) (ha : 0 < a) (L e : ℝ) :
    (∫ z in (0 : ℝ)..L, D.response p a e z) =
      2 * (∫ z in (0 : ℝ)..L, D.K p a z) - e * ∫ z in (0 : ℝ)..L, D.J p a z := by
  unfold response
  rw [integral_sub (((D.K_cont hp ha).intervalIntegrable _ _).const_mul 2)
    (((D.J_cont hp ha).intervalIntegrable _ _).const_mul e), integral_const_mul,
    integral_const_mul]

theorem weighted_response (hp : 0 ≤ p) (ha : 0 < a) {C : ℝ → ℝ} (hc : Tariff C)
    (hL : L ∈ Ioc (0 : ℝ) 1) (hl : 0 ≤ D.response p a e L) :
    C L * (∫ z in (0 : ℝ)..L, D.response p a e z) ≤
    2 * (∫ z in (0 : ℝ)..L, C z * D.K p a z) -
      e * (∫ z in (0 : ℝ)..L, C z * D.J p a z) := by
  refine (hc.multiplier hL (D.response_deriv hp ha e) (D.response_zero ..) hl
    (fun _ hz ↦ D.response_prefix hp ha hl hz)).trans_eq ?_
  rw [← integral_const_mul, ← integral_const_mul e,
    ← integral_sub (f := fun z ↦ 2 * (C z * D.K p a z)) (g := fun z ↦ e * (C z * D.J p a z))
      (((hc.cont.mul (D.K_cont hp ha)).intervalIntegrable _ _).const_mul _)
      (((hc.cont.mul (D.J_cont hp ha)).intervalIntegrable _ _).const_mul _)]
  apply integral_congr
  intro z _
  dsimp [response]
  ring

end ProphetSeparation.Calibration.Drift
