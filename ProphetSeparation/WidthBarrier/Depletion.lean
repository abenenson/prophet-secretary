module

public import ProphetSeparation.WidthBarrier.Aggregate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Leading correction to the reference reward

Use the survival error only against the first-order surplus correction.
The conditional moment error itself is already of second order in the
number of special labels, plus the background error.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Real Set

variable {n m N : ℕ} {G : BaseGame} (D : Pools n m N) (H : Large G m N)

private lemma exp_close {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x-y| := by
  have hu (a b : ℝ) (ha : 0 ≤ a) : exp (-a) - exp (-b) ≤ |b-a| := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos (-a)).le
    rw [← exp_add, show -a + (a-b) = -b by ring] at h
    have hl := mul_le_mul_of_nonneg_left (le_abs_self (b-a)) (exp_pos (-a)).le
    have hh := mul_le_of_le_one_left (abs_nonneg (b-a)) (exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    linarith
  exact abs_sub_le_iff.mpr ⟨(hu x y hx).trans_eq (abs_sub_comm _ _),hu y x hy⟩

private lemma interval_error {f g : ℝ → ℝ} {a b K : ℝ} (hk : 0 ≤ K)
    (hab : a ≤ b) (hl : b-a ≤ 1) (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (he : ∀ x ∈ Icc a b, |f x - g x| ≤ K) :
    |(∫ x in a..b, f x) - ∫ x in a..b, g x| ≤ K := by
  rw [← intervalIntegral.integral_sub hf hg, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) ?_).trans ?_
  · rw [uIoc_of_le hab]
    exact fun x hx ↦ by rw [Real.norm_eq_abs]; exact he _ (Ioc_subset_Icc_self hx)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  exact mul_le_of_le_one_right hk hl

private lemma integrated_rate (A : Finset (Fin n)) (s : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) (ha : D.s ∉ A) :
    let a := (fixedTest G N s).rate (H.game D)
    IntervalIntegrable (hazard A 0 a a) volume 0 1 := by
  let a := (fixedTest G N s).rate (H.game D)
  have hi (i) : IntervalIntegrable (a i) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((fixedTest G N s).rate_integrable (H.game D) i)
  have hp := H.quiet D ha ⟨le_rfl,zero_le_one⟩ s hs
  have hc (i) (h : i ∈ A) : ContinuousOn (fun u ↦ (quiet 0 (a i) u)⁻¹) (uIcc (0:ℝ) 1) :=
    (quiet_ac (hi i)).continuousOn.inv₀ (fun u hu ↦
      (hp u (by rwa [uIcc_of_le zero_le_one] at hu) i h).ne')
  have h := IntervalIntegrable.sum A (fun i h ↦ (hi i).mul_continuousOn (hc i h))
  simp only [Finset.sum_fn, ← div_eq_mul_inv] at h
  exact h

theorem alive_error {s u : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    |alive G (H.game D) N (D.R ∪ D.Z) 0 s u - exp (-exposure G.g G.g.Λ s u)| ≤
      labelConstant G * (1/(m:ℝ) + 1/(N:ℝ)) := by
  let a := (fixedTest G N s).rate (H.game D)
  have hi (i) : IntervalIntegrable (a i) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((fixedTest G N s).rate_integrable (H.game D) i)
  have h : D.s ∉ D.R ∪ D.Z := by simp [D.cover]
  have hp := H.quiet D h ⟨le_rfl,zero_le_one⟩ s hs
  rw [alive,survival_exp zero_le_one (fun i _ ↦ hi i) hp hu]
  refine (exp_close ?_ (exposure_bounds G.g _ s hu).1).trans ?_
  · refine intervalIntegral.integral_nonneg hu.1 fun x hx ↦ Finset.sum_nonneg fun i hi ↦ ?_
    exact div_nonneg (Test.rate_nonneg _ _ _ _) (hp x ⟨hx.1,hx.2.trans hu.2⟩ i hi).le
  have hK := labelConstant_nonneg G
  refine interval_error (by positivity) hu.1 (by simpa using hu.2)
    ((integrated_rate D H _ s hs h).mono_set ?_) (exposure_integrable G.g _ s u)
    (fun x hx ↦ hazard_error D H s ⟨hx.1,hx.2.trans hu.2⟩)
  rw [uIcc_of_le hu.1,uIcc_of_le zero_le_one]
  exact Icc_subset_Icc le_rfl hu.2

def depletionConstant (G : BaseGame) :=
  6 * testBound G + labelConstant G + labelConstant G * G.cap

theorem depletionConstant_nonneg (G : BaseGame) : 0 ≤ depletionConstant G := by
  have h := zero_le_one.trans (testBound_one G)
  have h' := labelConstant_nonneg G
  have hc := cap_nonneg G
  unfold depletionConstant
  positivity

private lemma correction_error {s u : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    |m * correction G (H.game D) N (D.R ∪ D.Z) s u -
      G.slice.mass^2 * depletionTerm G.g G.slice.ν s u| ≤
    depletionConstant G * (1/(m:ℝ) + m/(N:ℝ)) := by
  have hK := depletionConstant_nonneg G
  unfold correction depletionTerm survives
  split
  · simp only [mul_zero,zero_mul,sub_zero,abs_zero]
    positivity
  let a := alive G (H.game D) N (D.R ∪ D.Z) 0 s u
  let p := exp (-exposure G.g G.g.Λ s u)
  let e := excess G (H.game D) N (D.R ∪ D.Z) 0 s u (threshold G.g s u)
  let y := sliceSurplus G s u
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) H.special
  have hmp : 0 < (m:ℝ) := zero_lt_one.trans_le hm
  have ha : a ∈ Icc (0:ℝ) 1 := alive_mem G _ _ _ ⟨le_rfl,zero_le_one⟩ s hu
  have hy : |y| ≤ G.cap := by
    rw [← Real.norm_eq_abs]
    simpa [y,sliceSurplus] using
      norm_integral_le_of_norm_le_const (mark_bound G.toMinimizer G.slice s hu)
  have hh : |G.slice.mass^2 * y| ≤ G.cap := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ G.slice.mass_pos.le G.slice.mass_le)).trans hy
  have he : |(m:ℝ) * e - G.slice.mass^2 * y| ≤
      6*testBound G*(1/m) + labelConstant G*(m/N) := by
    have h := mul_le_mul_of_nonneg_left (excess_refined D H s hu) hmp.le
    rw [← abs_of_pos hmp, ← abs_mul,abs_of_pos hmp] at h
    convert h using 1
    · congr 1
      dsimp [e,y]
      field_simp
    · field_simp
  change |(m:ℝ) * (a*e) - G.slice.mass^2*(p*y)| ≤ _
  rw [show (m:ℝ) * (a*e) - G.slice.mass^2*(p*y) =
    a*(m*e - G.slice.mass^2*y) + (a-p)*(G.slice.mass^2*y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ha.1, abs_mul]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans he)
    (mul_le_mul (alive_error D H hs hu) hh (abs_nonneg _) (by
      have := labelConstant_nonneg G
      positivity))).trans ?_
  have hr := labelConstant_nonneg G
  have ht := zero_le_one.trans (testBound_one G)
  have hc := cap_nonneg G
  unfold depletionConstant
  rw [add_mul,add_mul,mul_right_comm (labelConstant G) G.cap]
  gcongr
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

/-- The first-order term is strictly negative. The scaled error tends to zero
as the special population grows and its share of the population tends to zero. -/
theorem reference_depletion :
    |(m:ℝ) * (timedReward (H.game D) (reference G D) - G.g.online) + G.deficit| ≤
      depletionConstant G * (1/(m:ℝ) + m/(N:ℝ)) := by
  have hq : positiveQuiet G (H.game D) N (D.R ∪ D.Z) 0 :=
    H.quiet D (by simp [D.cover]) ⟨le_rfl,zero_le_one⟩
  have h := unrounded_correction G D H.bg_pos H.separation (H.special.trans H.background)
  have hd := depletion_iterated G.toMinimizer G.slice
  have hk := depletionConstant_nonneg G
  rw [Large.game,h,add_sub_cancel_left,BaseGame.deficit,depletion,← sub_eq_add_neg,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  refine interval_error (by positivity) zero_le_one (by simp)
    ((correction_integral G _ _ _ hq).1.const_mul _) (hd.2.2.const_mul _) ?_
  intro s hs
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact interval_error (by positivity) zero_le_one (by simp)
    ((correction_integrable G _ _ _ hq hs).const_mul _) ((hd.2.1 s).const_mul _)
    (fun _ hu ↦ correction_error D H hs hu)

end ProphetSeparation.WidthBarrier
