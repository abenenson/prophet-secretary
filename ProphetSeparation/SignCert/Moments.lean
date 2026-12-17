module

public import ProphetSeparation.SignCert.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Moment calculus for the depletion certificate

The finite recurrence for normalized moments starts at index 16.
-/

@[expose] public section
noncomputable section
namespace ProphetSeparation.SignCert

open ProphetSeparation.SignCert (E M F)
open Real intervalIntegral
open MeasureTheory (volume)

/-- The normalized quantities used for downward recursion. -/
def H (s : ℝ) : ℕ → ℝ
  | 0 => exp s
  | k + 1 => (k + 1 : ℝ) * exp s * phi k s

variable (P x : ℝ) (k : ℕ)

theorem cont_E : Continuous (E P) := by
  unfold E
  fun_prop

theorem cont_integrand : Continuous (fun y ↦ y ^ k * E P y) :=
  (continuous_id.pow k).mul (cont_E P)

theorem deriv_E : HasDerivAt (E P) (-P * E P x) x := by
  unfold E
  simpa [mul_comm] using (((hasDerivAt_id' x).const_mul P).neg.exp)

theorem deriv_M : HasDerivAt (M P k) (x ^ k * E P x) x :=
  integral_hasDerivAt_right ((cont_integrand P k).intervalIntegrable _ _)
    (cont_integrand P k).aestronglyMeasurable.stronglyMeasurableAtFilter
    (cont_integrand P k).continuousAt

theorem cont_M : Continuous (M P k) :=
  continuous_iff_continuousAt.mpr fun y ↦ (deriv_M P y k).continuousAt

theorem M_scale : M P k x = x ^ (k + 1) * phi k (P * x) := by
  have h := smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun y ↦ y ^ k * E P y) x
  simp only [mul_zero, mul_one, smul_eq_mul, mul_pow, E, ← mul_assoc P x,
    mul_assoc (x ^ k), integral_const_mul] at h
  unfold phi M E
  rw [← h, pow_succ]
  ring

theorem phi_nonneg : 0 ≤ phi k P := by
  apply integral_nonneg zero_le_one
  exact fun y hy ↦ mul_nonneg (pow_nonneg hy.1 _) (exp_pos _).le

theorem phi_succ_le : phi (k + 1) P ≤ phi k P := by
  apply integral_mono_on zero_le_one ((cont_integrand P (k+1)).intervalIntegrable _ _)
    ((cont_integrand P k).intervalIntegrable _ _)
  intro y hy
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hy.1 hy.2 (Nat.le_succ k)) (exp_pos _).le

theorem mass_F : P * F P x = 1 - E P x := by
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f' := fun y ↦ -P * E P y) (fun y _ ↦ deriv_E P y)
    ((continuous_const.mul (cont_E P)).intervalIntegrable _ _)
  rw [integral_const_mul, show E P 0 = 1 by simp [E]] at h
  simp only [F, M, pow_zero, one_mul]
  linarith

theorem phi_step :
    (k + 1 : ℝ) * phi k P - P * phi (k + 1) P = exp (-P) := by
  let g := fun y ↦ (k + 1 : ℝ) * (y ^ k * E P y) - P * (y ^ (k + 1) * E P y)
  have h (y : ℝ) : HasDerivAt (fun t ↦ t ^ (k + 1) * E P t) (g y) y := by
    convert ((hasDerivAt_pow (k + 1) y).mul (deriv_E P y)) using 1
    simp only [g, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  have i := ((cont_integrand P k).intervalIntegrable (0 : ℝ) 1 (μ := volume))
  have i' := ((cont_integrand P (k+1)).intervalIntegrable (0 : ℝ) 1 (μ := volume))
  have e := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f' := g)
    (fun y _ ↦ h y) ((i.const_mul _).sub (i'.const_mul _))
  unfold g at e
  rw [integral_sub (i.const_mul _) (i'.const_mul _), integral_const_mul, integral_const_mul] at e
  simpa [phi, M, E] using e

theorem H_rec :
    H P k = 1 + P * H P (k + 1) / (k + 1 : ℝ) := by
  rw [H, show P * ((k + 1 : ℝ) * exp P * phi k P) / (k + 1 : ℝ) =
    exp P * (P * phi k P) by field_simp]
  have he : exp P * exp (-P) = 1 := by rw [← exp_add]; simp
  cases k with
  | zero =>
    rw [H, show P * phi 0 P = 1 - exp (-P) by simpa [E, F, phi] using mass_F P 1]
    linarith
  | succ n =>
    rw [H, show P * phi (n+1) P = (n+1 : ℝ) * phi n P - exp (-P) by
      linarith [phi_step P n]]
    linarith

theorem H_start (hP : P ∈ Set.Icc (0 : ℝ) 4) : H P 16 ∈ Set.Icc (1 : ℝ) 2 := by
  have e : H P 16 = 1 + P * (exp P * phi 16 P) := by
    rw [H_rec P 16, H.eq_2]
    norm_num
    ring
  have h : H P 16 = 16 * (exp P * phi 15 P) := by
    rw [show 16 = 15 + 1 from rfl, H]
    norm_num
    ring
  have lo := mul_nonneg (exp_pos P).le (phi_nonneg P 16)
  have hi := mul_le_mul_of_nonneg_left (phi_succ_le P 15) (exp_pos P).le
  constructor
  · linarith [mul_nonneg hP.1 lo]
  · linarith [mul_le_mul_of_nonneg_right hP.2 lo]

/-- Primitive of the moment as the horizon varies. -/
def T (P : ℝ) (k : ℕ) (x : ℝ) := ∫ y in (0 : ℝ)..x, M P k y

/-- Primitive including the constant-length tail. -/
def U (P : ℝ) (k : ℕ) (x : ℝ) := T P k x + (1-x) * M P k x

theorem T_eq : T P k x = x * M P k x - M P (k+1) x := by
  have h (y : ℝ) : HasDerivAt (fun t ↦ t * M P k t - M P (k+1) t) (M P k y) y := by
    convert ((hasDerivAt_id' y).mul (deriv_M P y k)).sub (deriv_M P y (k+1)) using 1
    simp only [pow_succ]
    ring
  have e := integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (f' := M P k)
    (fun y _ ↦ h y) ((cont_M P k).intervalIntegrable _ _)
  simpa [T, M] using e

theorem T_scale : T P k x =
    x^(k+1) * x * (phi k (P*x) - phi (k+1) (P*x)) := by
  rw [T_eq, M_scale, M_scale, pow_succ x (k+1)]
  ring

theorem U_scale : U P k x = x^(k+1) *
    (phi k (P*x) - phi (k+1) (P*x) + (1-x)*phi (k+1) (P*x)) := by
  rw [U, T_scale, M_scale]
  ring

theorem F_add (hP : 0 < P) (y : ℝ) : F P (x+y) = F P x + E P x * F P y := by
  apply mul_left_cancel₀ hP.ne'
  rw [mul_add, mul_left_comm P (E P x), mass_F, mass_F, mass_F]
  unfold E
  rw [mul_add, neg_add, exp_add]
  ring

theorem M_antitone (hx : 0 ≤ x) : Antitone (fun t ↦ M t k x) := by
  intro s t h
  apply integral_mono_on hx ((cont_integrand t k).intervalIntegrable _ _)
    ((cont_integrand s k).intervalIntegrable _ _)
  exact fun y hy ↦ mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h hy.1))) (pow_nonneg hy.1 _)

theorem M_mono {y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : M P k x ≤ M P k y := by
  unfold M
  rw [← integral_add_adjacent_intervals ((cont_integrand P k).intervalIntegrable 0 x)
    ((cont_integrand P k).intervalIntegrable x y)]
  exact le_add_of_nonneg_right (integral_nonneg hy fun t ht ↦
    mul_nonneg (pow_nonneg (hx.trans ht.1) _) (exp_pos _).le)

theorem F_sub_mono {y : ℝ} (hp : 0 ≤ P) (hx : 0 ≤ x) (hy : x ≤ y) :
    F P y - y ≤ F P x - x := by
  have e := integral_mono_on (μ := volume) hy ((cont_integrand P 0).intervalIntegrable x y)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun t ht ↦ by
      simp only [pow_zero, one_mul, E]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp (hx.trans ht.1))))
  rw [integral_const, smul_eq_mul, mul_one] at e
  unfold F M
  rw [← integral_add_adjacent_intervals ((cont_integrand P 0).intervalIntegrable 0 x)
    ((cont_integrand P 0).intervalIntegrable x y)]
  linarith

theorem phi_diff_identity :
    P * (phi 0 P - phi 1 P) = 1 - phi 0 P := by
  have h : P * phi 0 P = 1 - exp (-P) := by simpa [phi, F, E] using mass_F P 1
  have h' := phi_step P 0
  norm_num at h'
  linarith

theorem phi_lower (hp : 0 ≤ P) : 1 ≤ (1 + P) * phi 0 P := by
  rcases hp.eq_or_lt with he | hp
  · simp [← he, phi, M, E]
  have h : P * phi 0 P = 1 - exp (-P) := by simpa [phi, F, E] using mass_F P 1
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp P) (exp_pos (-P)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at e
  nlinarith [congrArg (fun x ↦ (P+1)*x) h]

theorem phi_diff_bounds (hp : 0 ≤ P) :
    phi 0 P - phi 1 P ∈ Set.Icc (0 : ℝ) (1/2) := by
  refine ⟨sub_nonneg.mpr (phi_succ_le P 0), ?_⟩
  have h := integral_mono_on (μ := volume) zero_le_one
    (((cont_integrand P 0).sub (cont_integrand P 1)).intervalIntegrable 0 1)
    ((continuous_const.sub continuous_id : Continuous (fun y : ℝ ↦ 1-y)).intervalIntegrable 0 1)
    (fun y hy ↦ by
      simp only [Pi.sub_apply, pow_zero, one_mul, pow_one]
      have e : E P y ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp hy.1))
      nlinarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hy.2)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub ((cont_integrand P 0).intervalIntegrable _ _)
    ((cont_integrand P 1).intervalIntegrable _ _),
    integral_sub intervalIntegrable_const
      ((continuous_id' : Continuous (fun x : ℝ ↦ x)).intervalIntegrable _ _),
    integral_const, integral_id] at h
  norm_num [phi, M] at h ⊢
  exact h

end ProphetSeparation.SignCert
