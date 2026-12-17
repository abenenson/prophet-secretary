module

public import ProphetSeparation.SignCert.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The allowable weights in the sign criterion

Integrability, the secant bound on each middle segment, and both bounds on
the integrated correction over the final segment.
-/

@[expose] public section
noncomputable section
namespace ProphetSeparation.SignCert

open ProphetSeparation.SignCert (E M F L D z v)
open Real intervalIntegral
open MeasureTheory (volume)

variable {P A B a b : ℝ} {W : ℝ → ℝ}

theorem Domain.sure_le (d : Domain P A B) : A ≤ 1 := d.sure.2.trans (by norm_num)

theorem Domain.horizon (d : Domain P A B) : D P A B ∈ Set.Icc (max A B) 1 := by
  have ht := mul_nonneg d.mass.1.le d.z_bounds.1.1
  have hl := (L_bounds ht (le_refl _) (d.z_bounds.2.trans_lt (by norm_num))).1
  have h : 0 ≤ L (P*z P A B) := (by positivity : 0 ≤ 1 + (1/2)*(P*z P A B) +
    (1/3)*(P*z P A B)*(P*z P A B)).trans (sub_nonneg.mp hl)
  have hm := max_le d.sure_le d.stream.2
  simp only [D, Set.mem_Icc]
  exact ⟨le_add_of_nonneg_right (le_min (sub_nonneg.mpr hm) (mul_nonneg d.z_bounds.1.1 h)),
    by linarith [min_le_left (1-max A B) (z P A B * L (P*z P A B))]⟩

theorem Domain.B_le (d : Domain P A B) : B ≤ D P A B :=
  (le_max_right _ _).trans d.horizon.1

theorem Weight.integrable (w : Weight P A B W) (d : Domain P A B) :
    IntervalIntegrable W volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
    w.measurable.aestronglyMeasurable (exp P)
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]
  have he : 1 ≤ exp P := one_le_exp_iff.mpr d.mass.1.le
  rcases le_or_gt x B with h | h
  · rw [w.initial _ ⟨hx.1.le, h⟩, abs_one]
    exact he
  rcases le_or_gt x (D P A B) with ht | ht
  · have hm := w.middle _ ⟨h,ht⟩
    rw [abs_of_nonneg (zero_le_one.trans hm.1)]
    exact hm.2.trans (exp_le_exp.mpr
      (mul_le_of_le_one_right d.mass.1.le (by linarith [hx.2, d.stream.1])))
  · have hm := w.tail _ ⟨ht,hx.2⟩
    rw [abs_of_nonneg ((exp_pos _).le.trans hm.1)]
    exact hm.2.trans (exp_le_exp.mpr
      (mul_le_of_le_one_right d.mass.1.le (by linarith [d.horizon.2, d.stream.1])))

theorem subint {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable f volume a b := by
  apply hf.mono_set
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
  exact Set.Icc_subset_Icc ha hb

theorem Weight.correction (w : Weight P A B W) (d : Domain P A B)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun x ↦ W x - 1) volume a b :=
  (subint (w.integrable d) ha hab hb).sub intervalIntegrable_const

theorem exp_chord (P B : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, exp (P*(x-B))) ≤ (b-a) * (1/2 * (exp (P*(a-B)) + exp (P*(b-B)))) := by
  rcases hab.eq_or_lt with he | hl
  · simp [he]
  let f := fun x ↦ exp (P*(x-B))
  have hi : IntervalIntegrable f volume a b := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have hj : IntervalIntegrable (fun x ↦ f (a+b-x)) volume a b := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have hs (x : ℝ) (hx : x ∈ Set.Icc a b) : f x + f (a+b-x) ≤ f a + f b := by
    let u := (b-x)/(b-a)
    let v := (x-a)/(b-a)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab)
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab)
    have hp := sub_pos.mpr hl
    have he : u+v = 1 := by unfold u v; field_simp; ring
    have e := convexOn_exp.2 (Set.mem_univ (P*(a-B))) (Set.mem_univ (P*(b-B))) hu hv he
    have g := convexOn_exp.2 (Set.mem_univ (P*(b-B))) (Set.mem_univ (P*(a-B))) hu hv he
    simp only [smul_eq_mul] at e g
    rw [show u*(P*(a-B))+v*(P*(b-B)) = P*(x-B) by unfold u v; field_simp; ring] at e
    rw [show u*(P*(b-B))+v*(P*(a-B)) = P*(a+b-x-B) by unfold u v; field_simp; ring] at g
    unfold f
    linarith [congrArg (fun z ↦ z*(exp (P*(a-B)) + exp (P*(b-B)))) he]
  have h := integral_mono_on hab (hi.add hj) intervalIntegrable_const hs
  rw [integral_add hi hj, integral_comp_sub_left, integral_const, smul_eq_mul,
    add_sub_cancel_right, add_sub_cancel_left] at h
  change (∫ x in a..b, f x) ≤ (b-a)*(1/2*(f a + f b))
  linarith

theorem Weight.middle_mass (w : Weight P A B W) (d : Domain P A B)
    (ha : B ≤ a) (hab : a ≤ b) (hb : b ≤ D P A B) :
    (∫ x in a..b, W x - 1) ∈ Set.Icc (0 : ℝ)
      ((b-a) * (1/2 * (exp (P*(a-B)) + exp (P*(b-B))) - 1)) := by
  have hi := subint (w.integrable d) (d.stream.1.le.trans ha) hab (hb.trans d.horizon.2)
  have he : IntervalIntegrable (fun x ↦ exp (P*(x-B))) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h (x : ℝ) (hx : x ∈ Set.Ioo a b) :=
    w.middle x ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩
  have h₁ := integral_mono_on_of_le_Ioo hab intervalIntegrable_const hi (fun x hx ↦ (h x hx).1)
  have h₂ := integral_mono_on_of_le_Ioo hab hi he (fun x hx ↦ (h x hx).2)
  rw [integral_sub hi intervalIntegrable_const, integral_const, smul_eq_mul, mul_one]
  rw [integral_const, smul_eq_mul, mul_one] at h₁
  exact ⟨sub_nonneg.mpr h₁, by linarith [exp_chord P B hab]⟩

theorem Weight.tail_mass (w : Weight P A B W) (d : Domain P A B) :
    let t := 1-D P A B
    (∫ x in D P A B..1, W x - 1) ∈ Set.Icc (F P t - t) (t * (exp (P*(D P A B-B))-1)) := by
  have hd := d.horizon.2
  have hi := subint (w.integrable d) (d.stream.1.le.trans d.B_le) hd le_rfl
  have he : IntervalIntegrable (fun x ↦ E P (x-D P A B)) volume (D P A B) 1 :=
    ((cont_E P).comp (continuous_id'.sub continuous_const)).intervalIntegrable _ _
  have h (x : ℝ) (hx : x ∈ Set.Ioo (D P A B) 1) := w.tail x ⟨hx.1, hx.2.le⟩
  have h₁ := integral_mono_on_of_le_Ioo hd he hi (fun x hx ↦ (h x hx).1)
  have h₂ := integral_mono_on_of_le_Ioo hd hi intervalIntegrable_const (fun x hx ↦ (h x hx).2)
  rw [integral_comp_sub_right, sub_self] at h₁
  rw [integral_const, smul_eq_mul] at h₂
  dsimp only
  rw [integral_sub hi intervalIntegrable_const, integral_const, smul_eq_mul, mul_one]
  simp only [F, M, pow_zero, one_mul]
  exact ⟨sub_le_sub h₁ le_rfl, by linarith⟩

end ProphetSeparation.SignCert
