module

public import ProphetSeparation.SignCert.Moments
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.GCongr

/-!
# Analytic enclosures on the unit interval

Taylor remainders for the survival function and its two moment families.
-/

@[expose] public section
noncomputable section
namespace ProphetSeparation.SignCert

open ProphetSeparation.SignCert (E M L z)
open Real intervalIntegral
open MeasureTheory (volume)

/-- Weight for the ordinary moment or for the difference of adjacent moments. -/
def kernel (k : ℕ) (dif : Bool) (y : ℝ) := y^k * (if dif then 1-y else 1)

/-- Corresponding integral at parameter s. -/
def basis (k : ℕ) (dif : Bool) (s : ℝ) :=
  if dif then phi k s - phi (k+1) s else phi k s

theorem exp_tangent {s t l : ℝ} (hs : l ≤ s) (ht : l ≤ t) :
    exp (-t) - exp (-s) + (t-s)*exp (-s) ∈
      Set.Icc (0 : ℝ) ((t-s)^2 * exp (-l) / 2) := by
  by_cases h : -s = -t
  · simp [neg_inj.mp h]
  obtain ⟨u, hu, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h
    (contDiff_exp.contDiffOn)
  have hd : derivWithin exp (Set.uIcc (-s) (-t)) (-s) = exp (-s) :=
    (hasDerivAt_exp _).hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc h _ Set.left_mem_uIcc)
  have hu' : u ≤ -l := hu.2.le.trans (max_le (neg_le_neg hs) (neg_le_neg ht))
  norm_num [hd, iteratedDeriv_succ, Real.deriv_exp] at he
  have e : exp (-t) - exp (-s) + (t-s)*exp (-s) = (t-s)^2 * exp u / 2 := by
    linarith
  rw [e]
  exact ⟨by positivity, div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu') (sq_nonneg _)) (by norm_num)⟩

variable (k : ℕ) (dif : Bool) (s : ℝ)

theorem kernel_cont : Continuous (kernel k dif) := by
  unfold kernel
  cases dif <;> simp <;> fun_prop

theorem kernel_nonneg {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ kernel k dif y := by
  exact mul_nonneg (pow_nonneg hy.1 _) (by split <;> linarith [hy.2])

theorem basis_eq : basis k dif s = ∫ y in (0 : ℝ)..1, kernel k dif y * E s y := by
  cases dif
  · simp [basis, phi, M, kernel]
  · simp only [basis, ↓reduceIte, phi, M]
    rw [← integral_sub ((cont_integrand s k).intervalIntegrable _ _)
      ((cont_integrand s (k+1)).intervalIntegrable _ _)]
    apply integral_congr
    intro y _
    simp only [kernel, ↓reduceIte, pow_succ]
    ring

theorem kernel_int : (∫ y in (0 : ℝ)..1, kernel (k+2) dif y) =
    1 / (if dif then ((k : ℝ)+3)*(k+4) else k+3) := by
  cases dif
  · simp [kernel, integral_pow]
    ring
  · have e : kernel (k+2) true = fun y ↦ y^(k+2) - y^(k+3) := by
      ext y
      simp only [kernel, ↓reduceIte, pow_succ]
      ring
    have i (n : ℕ) : IntervalIntegrable (fun y : ℝ ↦ y^n) volume 0 1 :=
      (continuous_id'.pow n).intervalIntegrable _ _
    rw [e, integral_sub (i (k+2)) (i (k+3))]
    simp [integral_pow]
    field_simp
    ring

theorem basis_tangent {t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : |t-s| ≤ r) :
    basis k dif t - basis k dif s + (t-s)*basis (k+1) dif s ∈ Set.Icc (0 : ℝ)
      ((1/2 * r * r) / (if dif then ((k : ℝ)+3)*(k+4) else k+3)) := by
  let g := fun y ↦ kernel k dif y * E t y - kernel k dif y * E s y +
    (t-s) * (kernel (k+1) dif y * E s y)
  have hi (m : ℕ) (a : ℝ) :
      IntervalIntegrable (fun y ↦ kernel m dif y * E a y) volume 0 1 :=
     ((kernel_cont m dif).mul (cont_E a)).intervalIntegrable
    (0 : ℝ) 1 (μ := volume)
  have hgi : IntervalIntegrable g volume 0 1 :=
    ((hi k t).sub (hi k s)).add ((hi (k+1) s).const_mul _)
  have e : basis k dif t - basis k dif s + (t-s)*basis (k+1) dif s =
      ∫ y in (0 : ℝ)..1, g y := by
    unfold g
    rw [integral_add ((hi k t).sub (hi k s)) ((hi (k+1) s).const_mul _),
      integral_sub (hi k t) (hi k s), integral_const_mul, basis_eq, basis_eq, basis_eq]
  have point (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      g y ∈ Set.Icc (0 : ℝ) ((1/2*r*r) * kernel (k+2) dif y) := by
    have h := exp_tangent (mul_nonneg hs hy.1) (mul_nonneg ht hy.1)
    rw [neg_zero, exp_zero, mul_one] at h
    have hr' : (t*y-s*y)^2 ≤ r^2 * y^2 := by
      rw [← sub_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hr.trans (le_abs_self _))) (sq_nonneg _)
    have h' := mul_le_mul_of_nonneg_left
      (h.2.trans (div_le_div_of_nonneg_right hr' (by norm_num))) (kernel_nonneg k dif hy)
    have h'' := mul_nonneg (kernel_nonneg k dif hy) h.1
    simp only [g, E, kernel, pow_succ] at h' h'' ⊢
    constructor <;> linarith
  rw [e]
  refine ⟨integral_nonneg zero_le_one fun y hy ↦ (point y hy).1, ?_⟩
  have hi' := integral_mono_on zero_le_one hgi
    (((kernel_cont (k+2) dif).intervalIntegrable _ _).const_mul (1/2*r*r))
    (fun y hy ↦ (point y hy).2)
  rw [integral_const_mul, kernel_int, ← mul_div_assoc, mul_one] at hi'
  exact hi'

theorem L_eq {t : ℝ} (ht : t < 1) :
    L t = ∫ y in (0 : ℝ)..1, 1 / (1-t*y) := by
  by_cases h : t = 0
  · simp [h, L]
  have e := integral_comp_sub_mul (a := 0) (b := 1) (fun y : ℝ ↦ 1/y) h 1
  rw [mul_one, mul_zero, sub_zero, integral_one_div_of_pos (sub_pos.mpr ht) zero_lt_one,
    one_div, log_inv, smul_eq_mul] at e
  rw [e, L, ite_eq_right h, div_eq_mul_inv, mul_comm]

theorem L_bounds {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : u < 1) :
    L t - (1 + (1/2)*t + (1/3)*t*t) ∈ Set.Icc (0 : ℝ) (u*u*u / (4*(1-u))) := by
  let f := fun y : ℝ ↦ 1 / (1-t*y)
  let p := fun y : ℝ ↦ 1 + t*y + (t*t)*y^2
  have hp : IntervalIntegrable p volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold p
    fun_prop
  have h (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 < 1-t*y := by
    nlinarith [hy.2]
  have hf : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div
      (continuous_const.sub (continuous_const.mul continuous_id')).continuousOn
      fun y hy ↦ (h y hy).ne'
  have ip : (∫ y in (0 : ℝ)..1, p y) = 1 + (1/2)*t + (1/3)*t*t := by
    have i (n : ℕ) : IntervalIntegrable (fun y : ℝ ↦ y^n) volume 0 1 :=
      (continuous_id'.pow n).intervalIntegrable _ _
    have i' : IntervalIntegrable (fun y ↦ t*y) volume 0 1 :=
      (continuous_const.mul continuous_id').intervalIntegrable _ _
    unfold p
    rw [integral_add (intervalIntegrable_const.add i') ((i 2).const_mul _),
      integral_add intervalIntegrable_const i', integral_const, integral_const_mul,
      integral_const_mul, integral_id, integral_pow]
    norm_num
    ring
  have point (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      f y - p y ∈ Set.Icc (0 : ℝ) (u^3 / (1-u) * y^3) := by
    have hden := h y hy
    have hy0 := hy.1
    have e : f y - p y = t^3 / (1-t*y) * y^3 := by
      unfold f p
      field_simp
      ring
    rw [e]
    refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ (by positivity)⟩
    exact div_le_div₀ (pow_nonneg (ht.trans htu) 3) (pow_le_pow_left₀ ht htu 3)
      (sub_pos.mpr hu) (by nlinarith [hy.2])
  rw [L_eq (htu.trans_lt hu), ← ip, ← integral_sub hf hp]
  refine ⟨integral_nonneg zero_le_one fun y hy ↦ (point y hy).1, ?_⟩
  have i : IntervalIntegrable (fun y : ℝ ↦ y^3) volume 0 1 :=
    (continuous_id'.pow 3).intervalIntegrable _ _
  have e := integral_mono_on zero_le_one (hf.sub hp) (i.const_mul (u^3/(1-u)))
    (fun y hy ↦ (point y hy).2)
  rw [integral_const_mul, integral_pow] at e
  apply e.trans
  norm_num
  have hpos := sub_pos.mpr hu
  field_simp
  exact le_of_eq (by ring)

variable {P A B : ℝ}

theorem Domain.z_bounds (d : Domain P A B) :
    z P A B ∈ Set.Icc (0 : ℝ) (B / 2) ∧ P * z P A B ≤ 3 / 4 := by
  let w := min A B
  have hp := d.mass.1
  have hb := d.stream.1
  have hw : 0 < w := lt_min d.sure.1 hb
  have hw' : w ≤ B := min_le_right _ _
  have hwa : w ≤ 724 / 1000 := (min_le_left A B).trans d.sure.2
  have hl := phi_diff_bounds (P*w) (by positivity)
  change w^2/B * (phi 0 (P*w) - phi 1 (P*w)) ∈ _ ∧ _
  refine ⟨⟨mul_nonneg (by positivity) hl.1, ?_⟩, ?_⟩
  · have e : w^2 / B ≤ B := (div_le_iff₀ hb).mpr (by nlinarith)
    exact (mul_le_mul e hl.2 hl.1 hb.le).trans_eq (by ring)
  · have h1 : P*w ≤ 3 := by nlinarith [d.mass.2]
    have h2 : 1 / 4 ≤ phi 0 (P*w) := by
      nlinarith [phi_lower (P*w) (by positivity), phi_nonneg (P*w) 0]
    have h3 : P * z P A B = w/B * (P*w * (phi 0 (P*w) - phi 1 (P*w))) := by
      unfold z w
      ring
    rw [h3]
    have e : w/B ≤ 1 := (div_le_one hb).mpr hw'
    calc
      _ ≤ 1 * (P*w * (phi 0 (P*w) - phi 1 (P*w))) :=
        mul_le_mul_of_nonneg_right e (mul_nonneg (by positivity) hl.1)
      _ ≤ _ := by rw [phi_diff_identity]; linarith

end ProphetSeparation.SignCert
