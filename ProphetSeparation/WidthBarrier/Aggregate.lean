module

public import ProphetSeparation.WidthBarrier.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Aggregate finite rates

Sum the uniform one-label bounds before conditioning on any count.
Removing the current label costs at most one ordinary rate. The initial
surplus requires the sharper expansion for the special population.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Finset
open Set (Icc Ico)
variable {n m N : ℕ} {G : BaseGame} (D : Pools n m N) (H : Large G m N)

def targetRate (p : Probe G N) := (∫ x, p.f x ∂G.g.Λ) + p.d

def rateSum (p : Probe G N) (A : Finset (Fin n)) (t s u : ℝ) :=
  ∑ i ∈ A, conditionalRate D H p t s u i


private lemma sum_error {A : Finset (Fin n)} {f : Fin n → ℝ} {v e : ℝ}
    (h : ∀ i ∈ A, |f i - v| ≤ e) :
    |(∑ i ∈ A, f i) - A.card * v| ≤ A.card * e := by
  have he := (abs_sum_le_sum_abs (fun i ↦ f i - v) A).trans (sum_le_sum h)
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul] using he

private lemma target_split (p : Probe G N) :
    targetRate p = G.slice.mass * (∫ x, p.f x ∂G.slice.ν) +
      ((∫ x, p.f x ∂residualIntensity G) + p.d) := by
  have h := (p.integral_on G.slice.absolutelyContinuous).smul_measure
    (c := ENNReal.ofReal G.slice.mass) ENNReal.ofReal_ne_top
  rw [targetRate,← intensity_split G,integral_add_measure (p.integral_on (residual_ac G)) h,
    integral_smul_measure, ENNReal.toReal_ofReal G.slice.mass_pos.le, smul_eq_mul]
  ring

private lemma special_sum (p : Probe G N) (s : ℝ) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc t 1) :
    |rateSum D H p D.R t s u - G.slice.mass * (∫ x, p.f x ∂G.slice.ν)| ≤
      labelConstant G / m := by
  have h := sum_error fun i (hi : i ∈ D.R) ↦ special_error D H p hi s ht hu
  have hm := H.pos
  rw [D.cardR,← mul_assoc,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at h
  exact h.trans_eq (by field_simp)

private lemma background_sum (p : Probe G N) (s : ℝ) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc t 1) :
    |rateSum D H p D.Z t s u - ((∫ x, p.f x ∂residualIntensity G) + p.d)| ≤
      labelConstant G / N := by
  have h := sum_error fun i (hi : i ∈ D.Z) ↦ background_error D H p hi s ht hu
  have hn := H.bg_pos
  rw [D.cardZ,← mul_assoc,mul_one_div_cancel (by positivity : (N:ℝ) ≠ 0),one_mul] at h
  exact h.trans_eq (by field_simp)

theorem full_rate (p : Probe G N) (s : ℝ) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc t 1) :
    |rateSum D H p (D.R ∪ D.Z) t s u - targetRate p| ≤
      labelConstant G * (1/(m:ℝ) + 1/(N:ℝ)) := by
  rw [rateSum,sum_union D.apart,target_split,add_sub_add_comm,mul_add,
    mul_one_div,mul_one_div]
  exact (abs_add_le _ _).trans (add_le_add
    (special_sum D H p s ht hu) (background_sum D H p s ht hu))

/-- Special surplus coefficient before survival weighting. -/
def sliceSurplus (G : BaseGame) (s u : ℝ) :=
  ∫ x, markTerm G.g G.slice.ν s u x ∂G.slice.ν

private lemma special_sum_refined (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let p := Probe.surplus G N H.separation s hu
    |rateSum D H p D.R 0 s u - (G.slice.mass * (∫ x, p.f x ∂G.slice.ν) +
      G.slice.mass^2/m * sliceSurplus G s u)| ≤ 6*testBound G/(m:ℝ)^2 := by
  have h := sum_error fun i (hi : i ∈ D.R) ↦ special_surplus D H hi s hu
  have hm := H.pos
  rw [D.cardR,mul_add,← mul_assoc,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),
    ← mul_assoc,show (m:ℝ)*(G.slice.mass/m)^2 = G.slice.mass^2/m from by field_simp] at h
  exact h.trans_eq (by field_simp)

theorem full_rate_refined (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let p := Probe.surplus G N H.separation s hu
    |rateSum D H p (D.R ∪ D.Z) 0 s u - targetRate p -
      G.slice.mass^2/m * sliceSurplus G s u| ≤ 6*testBound G/(m:ℝ)^2 + labelConstant G/N := by
  let p := Probe.surplus G N H.separation s hu
  have he := (abs_add_le _ _).trans (add_le_add
    (special_sum_refined D H s hu) (background_sum D H p s ⟨le_rfl,zero_le_one⟩ hu))
  dsimp only
  rw [rateSum,sum_union D.apart,target_split]
  refine le_trans (le_of_eq ?_) he
  congr 1
  unfold rateSum p
  ring

def aggregateConstant (G : BaseGame) :=
  labelConstant G + (labelConstant G + testBound G * (massBound G + 1))

theorem aggregateConstant_pos (G : BaseGame) : 0 < aggregateConstant G := by
  have h := labelConstant_nonneg G
  have ht : 0 < testBound G := zero_lt_one.trans_le (testBound_one G)
  have hm : 0 < massBound G := zero_lt_one.trans_le (massBound_one G)
  unfold aggregateConstant
  positivity

private lemma single_bound {x y C M r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (h : |x - r*y| ≤ C*r^2) (hy : |y| ≤ M) : |x| ≤ (C+M)*r := by
  have he := abs_add_le (x-r*y) (r*y)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg hr.1] at he
  exact he.trans (by
    rw [add_mul,mul_comm M]
    exact add_le_add (h.trans (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_right hr.1 hr.2) hC))
        (mul_le_mul_of_nonneg_left hy hr.1))

private lemma missing_label (p : Probe G N) (s : ℝ) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc t 1) (i : Fin n) (hi : i ∈ D.R ∪ D.Z) :
    |conditionalRate D H p t s u i| ≤
      (labelConstant G + testBound G * (massBound G+1)) * (1/(m:ℝ)+1/(N:ℝ)) := by
  have hc := labelConstant_nonneg G
  have h₁ := zero_le_one.trans (testBound_one G)
  have h₂ := zero_le_one.trans (massBound_one G)
  have hm : 1/(m:ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr H.pos)).mpr (by exact_mod_cast H.pos)
  have hn : 1/(N:ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr H.bg_pos)).mpr (by exact_mod_cast H.bg_pos)
  rcases Finset.mem_union.mp hi with hR|hZ
  · have h := special_error D H p hR s ht hu
    rw [div_eq_mul_one_div,mul_assoc,mul_left_comm G.slice.mass] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity :
      0 ≤ 1/(N:ℝ))) (by positivity))
    refine single_bound ⟨by positivity,hm⟩ hc h ?_
    rw [abs_mul,abs_of_pos G.slice.mass_pos,← Real.norm_eq_abs]
    have he : ‖∫ x, p.f x ∂G.slice.ν‖ ≤ testBound G := by
      simpa using norm_integral_le_of_norm_le_const (μ := G.slice.ν) (f := p.f)
        (C := testBound G) (by
          filter_upwards [G.slice.absolutelyContinuous.ae_le p.bounded] with x hx
          rwa [Real.norm_eq_abs])
    exact ((mul_le_of_le_one_left (norm_nonneg _) G.slice.mass_le).trans he).trans
      (le_mul_of_one_le_right h₁ (le_add_of_nonneg_left h₂))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity :
    0 ≤ 1/(m:ℝ))) (by positivity))
  refine single_bound ⟨by positivity,hn⟩ hc (background_error D H p hZ s ht hu) ?_
  rw [mul_add,mul_one]
  refine (abs_add_le _ _).trans (add_le_add ?_ p.drift)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := testBound G) ?_).trans
    (mul_le_mul_of_nonneg_left (residual_mass G) h₁)
  filter_upwards [(residual_ac G).ae_le p.bounded] with x hx
  rwa [Real.norm_eq_abs]

theorem erased_rate (p : Probe G N) (s : ℝ) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc t 1) (j : Fin n) :
    |rateSum D H p ((D.R ∪ D.Z).erase j) t s u - targetRate p| ≤
      aggregateConstant G * (1/(m:ℝ) + 1/(N:ℝ)) := by
  have h := full_rate D H p s ht hu
  by_cases hj : j ∈ D.R ∪ D.Z
  · rw [rateSum,← Finset.add_sum_erase _ _ hj] at h
    rw [rateSum,aggregateConstant,add_mul]
    have e := (abs_sub _ _).trans (add_le_add h (missing_label D H p s ht hu j hj))
    exact (le_of_eq (by congr 1; ring)).trans e
  rw [Finset.erase_eq_of_notMem hj]
  have h₁ := zero_le_one.trans (testBound_one G)
  have h₂ := zero_le_one.trans (massBound_one G)
  have hc := labelConstant_nonneg G
  exact h.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (by positivity))

private lemma surplus_integral (q : Test) (I : General.Instance n) (i : Fin n) (u v : ℝ) :
    (∫ x, if q.take u x then x-v else 0 ∂I.law i) =
      q.payment I i u - q.rate I i u * v := by
  let E := {x | q.take u x = true}
  have he : MeasurableSet E := (measurable_const.prodMk measurable_id) q.borel
  have hi : Integrable (fun x ↦ if q.take u x then x else 0) (I.law i) :=
    ((General.integrable_offer I i).indicator he).congr (ae_of_all _ fun x ↦ by
      cases h : q.take u x <;> simp [Set.indicator,E,h])
  have hj : Integrable (fun x ↦ if q.take u x then (1:ℝ) else 0) (I.law i) :=
    ((integrable_const (1:ℝ)).indicator he).congr (ae_of_all _ fun x ↦ by
      cases h : q.take u x <;> simp [Set.indicator,E,h])
  rw [Test.payment,Test.rate,← integral_mul_const,← integral_sub hi (hj.mul_const _)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by cases h : q.take u x <;> simp [h])

theorem excess_rate (A : Finset (Fin n)) (t s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let p := Probe.surplus G N H.separation s hu
    excess G (H.game D) N A t s u (threshold G.g s u) =
      rateSum D H p A t s u - targetRate p := by
  let p := Probe.surplus G N H.separation s hu
  let v := threshold G.g s u
  have htarget : targetRate p = G.g.growth v := by
    rw [targetRate,integral_congr_ae (surplus_ae H.separation s hu),G.g.growth_eq,add_comm]
    rfl
  dsimp only
  rw [htarget,excess,RunningGame.discrepancy]
  congr 1
  unfold hazard rateSum
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he := surplus_integral (fixedTest G N s) (H.game D) i u v
  change _ = (∫ x, if (fixedTest G N s).take u x then x-v else 0 ∂(H.game D).law i) / _
  rw [he,sub_div]
  unfold v
  ring

/-- Uniform pointwise residual bound, including the current-label exclusion. -/
theorem erased_excess (j : Fin n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ)
    {u : ℝ} (hu : u ∈ Icc t 1) :
    |excess G (H.game D) N ((D.R ∪ D.Z).erase j) t s u (threshold G.g s u)| ≤
      aggregateConstant G * (1/(m:ℝ) + 1/(N:ℝ)) := by
  rw [excess_rate D H _ _ _ ⟨ht.1.trans hu.1,hu.2⟩]
  exact erased_rate D H _ s ht hu j

/-- Mean continuation before revealing the two counts. K depends only on
the base game, uniformly in the removed label, status and time. -/
theorem suffix_mean_bound (j : Fin n) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (b : Bool) :
    |suffixMean G (H.game D) N ((D.R ∪ D.Z).erase j) t b - curve G b (1-t)| ≤
      aggregateConstant G * (1/(m:ℝ) + 1/(N:ℝ)) := by
  have h := Set.Ico_subset_Icc_self ht
  refine suffixMean_error G (H.game D) N _ ht
    (mul_nonneg (aggregateConstant_pos G).le (by positivity))
    (fun s _ _ hu ↦ erased_excess D H j h s hu) ?_ b
  exact H.quiet D (by simp [D.cover]) h

theorem excess_refined (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |excess G (H.game D) N (D.R ∪ D.Z) 0 s u (threshold G.g s u) -
      G.slice.mass^2/m * sliceSurplus G s u| ≤ 6*testBound G/(m:ℝ)^2 + labelConstant G/N := by
  rw [excess_rate D H _ _ _ hu]
  exact full_rate_refined D H s hu

theorem hazard_error (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let a := (fixedTest G N s).rate (H.game D)
    |hazard (D.R ∪ D.Z) 0 a a u - ∫ c, accept G.g s u c ∂G.g.Λ| ≤
      labelConstant G * (1/(m:ℝ) + 1/(N:ℝ)) := by
  have h := full_rate D H (Probe.arrival G N H.separation s (u := u)) s ⟨le_rfl,zero_le_one⟩ hu
  rw [targetRate,integral_congr_ae (arrival_ae H.separation s hu)] at h
  simp only [Probe.arrival,add_zero] at h
  exact h

end ProphetSeparation.WidthBarrier
