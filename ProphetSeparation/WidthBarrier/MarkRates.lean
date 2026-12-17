module

public import ProphetSeparation.WidthBarrier.Balance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Ordinary and upgraded mark integrals

The empty atom contributes nothing to a test vanishing at zero. At scale
r the nonempty density against the original intensity is r exp(−r tail).
The same integral estimates apply to qualification and to surplus.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Real Set
variable {n m N : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ}


theorem maximumLaw_integral [IsFiniteMeasure μ] (hf : Integrable f (maximumLaw μ))
    (hz : f 0 = 0) :
    (∫ x, f x ∂maximumLaw μ) = ∫ x, exp (-μ.real (Ioi x)) * f x ∂μ := by
  have hm : Monotone fun x ↦ -μ.real (Ioi x) :=
    fun _ _ h ↦ neg_le_neg (measureReal_mono (Ioi_subset_Ioi h))
  unfold maximumLaw at *
  rw [integral_add_measure hf.left_of_add_measure hf.right_of_add_measure,
    integral_smul_measure,integral_dirac,hz,smul_zero,zero_add,
    integral_withDensity_eq_integral_toReal_smul hm.measurable.exp.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]

theorem upgrade_integral {p b : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hf : Integrable f μ) :
    (∫ x, f x ∂upgrade μ p b) = (1-p) * (∫ x, f x ∂μ) + p * f b := by
  rw [upgrade,integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
    ((show Integrable f (Measure.dirac b) from integrable_dirac (by finiteness)).smul_measure
      ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_dirac,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),ENNReal.toReal_ofReal hp.1]

def damp (μ : Measure ℝ) (r : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  exp (-(r * μ.real (Ioi x))) * f x

variable {r M : ℝ}

theorem scaled_maximum [IsFiniteMeasure μ] (hr : 0 ≤ r)
    (hf : Integrable f (maximumLaw (ENNReal.ofReal r • μ))) (hz : f 0 = 0) :
    (∫ x, f x ∂maximumLaw (ENNReal.ofReal r • μ)) = r * ∫ x, damp μ r f x ∂μ := by
  have : IsFiniteMeasure (ENNReal.ofReal r • μ) := by
    constructor; rw [smul_apply,smul_eq_mul]; finiteness
  rw [maximumLaw_integral hf hz,integral_smul_measure,ENNReal.toReal_ofReal hr,smul_eq_mul]
  simp only [Measure.real,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr,damp]

theorem damp_integrable [IsFiniteMeasure μ] (hr : 0 ≤ r) (hf : Integrable f μ) :
    Integrable (damp μ r f) μ := by
  have hm : Antitone fun x ↦ μ.real (Ioi x) :=
    fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  refine hf.bdd_mul ((measurable_const.mul hm.measurable).neg.exp.aestronglyMeasurable)
    (c := 1) ?_
  exact ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr measureReal_nonneg))

theorem damp_error [IsFiniteMeasure μ] (hr : 0 ≤ r)
    (hi : Integrable f μ) (hf : ∀ᵐ x ∂μ, |f x| ≤ M) :
    |(∫ x, damp μ r f x ∂μ) - ∫ x, f x ∂μ| ≤ r * M * (μ.real univ)^2 := by
  rw [← integral_sub (damp_integrable hr hi) hi,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := r * μ.real univ * M) ?_).trans ?_
  · filter_upwards [hf] with x hx
    rw [Real.norm_eq_abs,damp,← sub_one_mul,abs_mul]
    refine mul_le_mul ?_ hx (abs_nonneg _) (mul_nonneg hr measureReal_nonneg)
    have h : 0 ≤ r * μ.real (Ioi x) := mul_nonneg hr measureReal_nonneg
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h)))]
    exact le_trans (by linarith [add_one_le_exp (-(r*μ.real (Ioi x)))] :
      -(exp (-(r*μ.real (Ioi x))) - 1) ≤ r * μ.real (Ioi x))
        (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hr)
  · exact le_of_eq (by ring)

private lemma quotient_error {q A T : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (1-r) 1)
    (hhalf : 1/2 ≤ q) (hA : A ∈ Icc (0:ℝ) 1) (hT : T ∈ Icc (0:ℝ) 1)
    (he : |q-(1-r*A)| ≤ r^2) :
    |exp (-(r*T)) / q - (1+r*(A-T))| ≤ 6*r^2 := by
  have hp : 0 < q := by linarith
  have ht : |-(r*T)| ≤ r := by
    rw [abs_neg,abs_of_nonneg (mul_nonneg hr.1 hT.1)]
    exact mul_le_of_le_one_right hr.1 hT.2
  have hd := (abs_exp_sub_one_sub_id_le (ht.trans hr.2)).trans
    (sq_le_sq.mpr (ht.trans (le_abs_self _)))
  have hf : |(1-q)*(r*(A-T))| ≤ r^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq.2),abs_of_nonneg hr.1,sq]
    refine mul_le_mul (by linarith [hq.1]) (mul_le_of_le_one_right hr.1 ?_)
      (by have := hr.1; positivity) hr.1
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hT.1).trans hA.2,(sub_le_self _ hA.1).trans hT.2⟩
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp, div_le_iff₀ hp]
  have hq' := mul_le_mul_of_nonneg_left hhalf (sq_nonneg r)
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hf).1,(abs_le.mp hf).2,(abs_le.mp he).1,
    (abs_le.mp he).2,(abs_le.mp hd).1,(abs_le.mp hd).2]

/-- Expansion after dividing by the quiet probability. In the application
A is the cumulative probability of qualification against the unscaled
slice, and q differs from 1−rA by at most r². -/
theorem slice_expansion [IsProbabilityMeasure μ] {q A : ℝ} (hM : 0 ≤ M)
    (hr : r ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (1-r) 1) (hhalf : 1/2 ≤ q)
    (hA : A ∈ Icc (0:ℝ) 1) (he : |q-(1-r*A)| ≤ r^2)
    (hi : Integrable f μ) (hf : ∀ᵐ x ∂μ, |f x| ≤ M) :
    |(r * ∫ x, damp μ r f x ∂μ) / q -
      (r * (∫ x, f x ∂μ) + r^2 * ∫ x, f x * (A - μ.real (Ioi x)) ∂μ)| ≤
      6*M*r^3 := by
  have hm : Antitone fun x ↦ μ.real (Ioi x) :=
    fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  have ht (x : ℝ) : μ.real (Ioi x) ∈ Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hfi : Integrable (fun x ↦ f x * (A - μ.real (Ioi x))) μ := by
    refine hi.mul_bdd (measurable_const.sub hm.measurable).aestronglyMeasurable (c := 1) ?_
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (ht x).1).trans hA.2,
        (sub_le_self _ hA.1).trans (ht x).2⟩
  erw [← integral_const_mul, ← integral_div,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul r) (hfi.const_mul _),
    ← integral_sub (((damp_integrable hr.1 hi).const_mul r).div_const q)
      ((hi.const_mul r).add (hfi.const_mul (r^2))),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 6*M*r^3) ?_).trans (by simp)
  filter_upwards [hf] with x hx
  rw [Real.norm_eq_abs, damp]
  have h : r * (exp (-(r*μ.real (Ioi x))) * f x) / q -
      (r * f x + r^2 * (f x * (A-μ.real (Ioi x)))) =
      r * f x * (exp (-(r*μ.real (Ioi x))) / q - (1+r*(A-μ.real (Ioi x)))) := by ring
  rw [Pi.add_apply,h,abs_mul,abs_mul,abs_of_nonneg hr.1]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hx hr.1)
    (quotient_error hr hq hhalf hA (ht x) he) (abs_nonneg _) (mul_nonneg hr.1 hM)).trans_eq
      (by ring)

/-- Uniform constant in the single-label estimate. P bounds the unscaled
mass and M bounds the ordinary test, drift and prize correction. -/
def rateConstant (M P : ℝ) :=
  2*(M*P^2 + M*P + M + (P+1)*(M*P+M))

private lemma divide_quiet {X d q P : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hP : 0 ≤ P) (hq : q ∈ Icc (1-r*(P+1)) 1) (hhalf : 1/2 ≤ q)
    (hd : |d| ≤ M*P+M) (he : |X - r*d| ≤ (M*P^2 + M*P + M)*r^2) :
    |X/q - r*d| ≤ rateConstant M P * r^2 := by
  have hpos : 0 < q := by linarith
  rw [div_sub' hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  have h : |(1-q)*(r*d)| ≤ r*(P+1) * (r*(M*P+M)) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq.2),abs_of_nonneg hr]
    exact mul_le_mul (by linarith [hq.1]) (mul_le_mul_of_nonneg_left hd hr)
      (mul_nonneg hr (abs_nonneg _)) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hhalf (by unfold rateConstant; positivity :
    0 ≤ rateConstant M P*r^2))
  unfold rateConstant
  exact abs_le.mpr ⟨by linarith [(abs_le.mp he).1,(abs_le.mp h).1],
    by linarith [(abs_le.mp he).2,(abs_le.mp h).2]⟩

theorem rate_error [IsFiniteMeasure μ] {P p b d q : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hP : μ.real univ ≤ P)
    (hp : p ∈ Icc (0:ℝ) (r^2)) (hp' : p ≤ 1) (hd : |d| ≤ M)
    (hb : |p*b - r*d| ≤ M*r^2)
    (hq : q ∈ Icc (1-r*(P+1)) 1) (hhalf : 1/2 ≤ q)
    (hr' : r ≤ 1) (hi : Integrable f μ) (hf : ∀ᵐ x ∂μ, |f x| ≤ M) :
    |((1-p)*(r * ∫ x, damp μ r f x ∂μ) + p*b) / q -
      r*((∫ x, f x ∂μ) + d)| ≤ rateConstant M P * r^2 := by
  have hP' := measureReal_nonneg.trans hP
  have h₁ : |∫ x, f x ∂μ| ≤ M*P := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans
      (mul_le_mul_of_nonneg_left hP hM)
    exact hf.mono fun _ hx ↦ by rwa [Real.norm_eq_abs]
  refine divide_quiet hr hM hP' hq hhalf ((abs_add_le _ _).trans (add_le_add h₁ hd)) ?_
  have h₂ : |(1-p)*r*((∫ x, damp μ r f x ∂μ) - ∫ x, f x ∂μ)| ≤
      r*(r*M*P^2) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp'),abs_of_nonneg hr]
    exact mul_le_mul (mul_le_of_le_one_left hr (sub_le_self _ hp.1))
      ((damp_error hr hi hf).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ measureReal_nonneg hP 2) (by positivity))) (abs_nonneg _) hr
  have h₃ : |p*r*(∫ x, f x ∂μ)| ≤ r^2*(M*P) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hp.1 hr)]
    exact mul_le_mul ((mul_le_of_le_one_right hp.1 hr').trans hp.2) h₁
      (abs_nonneg _) (sq_nonneg _)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₂).1,(abs_le.mp h₃).2,(abs_le.mp hb).1],
    by linarith [(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp hb).2]⟩

end ProphetSeparation.WidthBarrier
