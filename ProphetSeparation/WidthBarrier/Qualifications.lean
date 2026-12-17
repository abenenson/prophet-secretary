module

public import ProphetSeparation.WidthBarrier.Hazards
public import ProphetSeparation.WidthBarrier.Observations
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-!
# First qualification among independent labels

Conditional on the sure date, the reference rule uses fixed acceptance
sets in date and value. Under the product law, qualification of one label
depends only on that pair of coordinates. This gives the exact product
survival formula and the contribution of each label to the first payment.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Finset
open Set (Ioc Icc uIcc uIcc_of_le Icc_subset_Icc)
variable {n : ℕ}

/-- A deterministic acceptance set in date and mark. Any sure date
conditioning is a fixed parameter of the set. -/
structure Test where
  take : ℝ → ℝ → Bool
  borel : MeasurableSet {p : ℝ × ℝ | take p.1 p.2 = true}

namespace Test
variable (q : Test) (I : General.Instance n)

/-- Indicators up to and including u, with earlier dates through t discarded. -/
def miss (t u r x : ℝ) := if r ∈ Ioc t u ∧ q.take r x then (0:ℝ) else 1

def noHit (A : Finset (Fin n)) (t u : ℝ) (z : Sample n) :=
  ∏ i ∈ A, q.miss t u (z.1 i) (z.2 i)

def rate (i : Fin n) (u : ℝ) :=
  ∫ x, if q.take u x then (1:ℝ) else 0 ∂I.law i

def payment (i : Fin n) (u : ℝ) :=
  ∫ x, if q.take u x then x else (0:ℝ) ∂I.law i


private lemma masked {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    {b : Ω → Bool} (hm : MeasurableSet {z | b z = true}) (hi : Integrable f μ) :
    Integrable (fun z ↦ if b z then f z else 0) μ := by
  refine (hi.indicator hm).congr (ae_of_all _ fun z ↦ ?_)
  cases h : b z <;> simp [Set.indicator,h]

theorem rate_integrable (i : Fin n) : Integrable (q.rate I i) dateLaw := by
  have h : Integrable (fun p : ℝ × ℝ ↦ if q.take p.1 p.2 then (1:ℝ) else 0)
      (dateLaw.prod (I.law i)) :=
    masked q.borel (integrable_const _)
  exact h.integral_prod_left

theorem payment_integrable (i : Fin n) : Integrable (q.payment I i) dateLaw := by
  have h : Integrable (fun p : ℝ × ℝ ↦ if q.take p.1 p.2 then p.2 else 0)
      (dateLaw.prod (I.law i)) :=
    masked q.borel ((General.integrable_offer I i).comp_snd dateLaw)
  exact h.integral_prod_left

theorem rate_nonneg (i : Fin n) (u : ℝ) : 0 ≤ q.rate I i u :=
  integral_nonneg fun _ ↦ by split <;> simp

theorem miss_bounds (t u r x : ℝ) : q.miss t u r x ∈ Icc (0:ℝ) 1 := by
  unfold miss
  split <;> simp

theorem noHit_bounds (A : Finset (Fin n)) (t u : ℝ) (z : Sample n) :
    q.noHit A t u z ∈ Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun _ _ ↦ (q.miss_bounds _ _ _ _).1,
    prod_le_one₀ (fun _ _ ↦ (q.miss_bounds _ _ _ _).1)
      fun _ _ ↦ (q.miss_bounds _ _ _ _).2⟩

theorem noHit_measurable (A : Finset (Fin n)) (t : ℝ) :
    Measurable fun p : ℝ × Sample n ↦ q.noHit A t p.1 p.2 := by
  apply Finset.measurable_fun_prod
  intro i _
  have hr : Measurable (fun p : ℝ × Sample n ↦ p.2.1 i) := by fun_prop
  have hx : Measurable (fun p : ℝ × Sample n ↦ p.2.2 i) := by fun_prop
  exact Measurable.ite (((measurableSet_lt measurable_const hr).inter
    (measurableSet_le hr measurable_fst)).inter ((hr.prodMk hx) q.borel))
      measurable_const measurable_const

theorem noHit_integrable (A : Finset (Fin n)) (t u : ℝ) :
    Integrable (q.noHit A t u) (sampleLaw I) := by
  refine Integrable.of_bound ((q.noHit_measurable A t).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun z ↦ by
    have h := q.noHit_bounds A t u z
    rw [Real.norm_of_nonneg h.1]; exact h.2

theorem miss_integral (i : Fin n) {t u : ℝ} (ht : 0 ≤ t) (hu : u ∈ Icc t 1) :
    (∫ r, ∫ x, q.miss t u r x ∂I.law i ∂dateLaw) = quiet t (q.rate I i) u := by
  have he (r : ℝ) : (∫ x, q.miss t u r x ∂I.law i) =
      1 - (Ioc t u).indicator (q.rate I i) r := by
    by_cases h : r ∈ Ioc t u
    · have hm : MeasurableSet {x | q.take r x = true} :=
        (measurable_const.prodMk measurable_id) q.borel
      have hi : Integrable (fun x ↦ if q.take r x then (1:ℝ) else 0) (I.law i) :=
        masked hm (integrable_const _)
      have hc : (∫ _ : ℝ, (1:ℝ) ∂I.law i) = 1 := by simp
      rw [Set.indicator_of_mem h, rate]
      conv_rhs => lhs; rw [← hc]
      rw [← integral_sub (integrable_const _) hi]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [miss,h]; split <;> simp)
    simp [miss,h]
  simp_rw [he]
  rw [integral_sub (integrable_const _) ((q.rate_integrable I i).indicator measurableSet_Ioc),
    integral_indicator measurableSet_Ioc,quiet,intervalIntegral.integral_of_le hu.1]
  simp [dateLaw,Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc ht hu.2)]

private lemma factor (A : Finset (Fin n)) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (f : Fin n → ℝ → ℝ) :
    (∫ x, ∏ i ∈ A, f i (x i) ∂Measure.pi μ) =
      ∏ i ∈ A, ∫ y, f i y ∂μ i := by
  let g (i : Fin n) (y : ℝ) := if i ∈ A then f i y else 1
  have hg (x : Draw n) : (∏ i, g i (x i)) = ∏ i ∈ A, f i (x i) := by
    simp [g]
  have hi (i) : (∫ y, g i y ∂μ i) = if i ∈ A then ∫ y, f i y ∂μ i else 1 := by
    by_cases h : i ∈ A <;> simp [g,h]
  simp_rw [← hg, integral_fintype_prod_eq_prod, hi]
  simp

/-- With the sure date and hence the acceptance set fixed, the independent
date and mark products in sampleLaw give exact joint survival. The mark
laws may already incorporate independent upgrade coins. -/
theorem survival_eq (A : Finset (Fin n)) {t u : ℝ} (ht : 0 ≤ t) (hu : u ∈ Icc t 1) :
    (∫ z, q.noHit A t u z ∂sampleLaw I) = survival A t (q.rate I) u := by
  rw [sampleLaw, integral_prod _ (q.noHit_integrable I A t u)]
  have he (r : Draw n) :
      (∫ x, q.noHit A t u (r,x) ∂Measure.pi I.law) =
        ∏ i ∈ A, ∫ x, q.miss t u (r i) x ∂I.law i :=
    factor A I.law (fun i ↦ q.miss t u (r i))
  simp_rw [he]
  exact (factor A (fun _ ↦ dateLaw) (fun i r ↦ ∫ x, q.miss t u r x ∂I.law i)).trans
    (prod_congr rfl fun i _ ↦ q.miss_integral I i ht hu)

/-- Payment for label j in the window (t,v] if it qualifies and no
other label of A qualified earlier. Ties have probability zero. -/
def paymentAt (A : Finset (Fin n)) (t v : ℝ) (j : Fin n) (z : Sample n) :=
  q.noHit (A.erase j) t (z.1 j) z *
    (if z.1 j ∈ Ioc t v ∧ q.take (z.1 j) (z.2 j) then z.2 j else 0)

theorem paymentAt_integrable (A : Finset (Fin n)) (t v : ℝ) (j : Fin n) :
    Integrable (q.paymentAt A t v j) (sampleLaw I) := by
  have hr : Measurable fun z : Sample n ↦ z.1 j := by fun_prop
  have hx : Measurable fun z : Sample n ↦ z.2 j := by fun_prop
  have hi : Integrable (fun z : Sample n ↦ z.2 j) (sampleLaw I) :=
    (((measurePreserving_eval I.law j).integrable_comp
      (General.integrable_offer I j).aestronglyMeasurable).mpr
        (General.integrable_offer I j)).comp_snd (dates n)
  have hm : MeasurableSet {z : Sample n | z.1 j ∈ Ioc t v ∧ q.take (z.1 j) (z.2 j)} :=
    (hr measurableSet_Ioc).inter ((hr.prodMk hx) q.borel)
  have hN := (q.noHit_measurable (A.erase j) t).comp (hr.prodMk measurable_id)
  have h := (hi.indicator hm).bdd_mul hN.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun z ↦ by
      have hz := q.noHit_bounds (A.erase j) t (z.1 j) z
      exact (Real.norm_of_nonneg hz.1).le.trans hz.2)
  refine h.congr (ae_of_all _ fun z ↦ ?_)
  by_cases e : z.1 j ∈ Ioc t v ∧ q.take (z.1 j) (z.2 j) <;>
    simp only [Set.indicator,Set.mem_ofPred_eq,e,paymentAt,Function.comp_apply,id_eq,↓reduceIte]

private lemma noHit_update (A : Finset (Fin n)) (t r x : ℝ) (j : Fin n) (z : Sample n) :
    q.noHit (A.erase j) t r (observeAt j r x z) = q.noHit (A.erase j) t r z := by
  apply prod_congr rfl
  intro i hi
  simp [observeAt,(mem_erase.mp hi).1]

private lemma refresh_pair (j : Fin n) :
    MeasurePreserving (fun p : ℝ × ℝ × Sample n ↦ observeAt j p.1 p.2.1 p.2.2)
      (dateLaw.prod ((I.law j).prod (sampleLaw I))) (sampleLaw I) :=
  (observeAt_preserving I j).comp
    ((measurePreserving_prodAssoc (I.law j) dateLaw (sampleLaw I)).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id (sampleLaw I))).comp
        (measurePreserving_prodAssoc dateLaw (I.law j) (sampleLaw I)).symm))

private lemma integrate_pair (j : Fin n) {f : Sample n → ℝ} (hi : Integrable f (sampleLaw I)) :
    (∫ z, f z ∂sampleLaw I) =
      ∫ r, ∫ x, ∫ z, f (observeAt j r x z) ∂sampleLaw I ∂I.law j ∂dateLaw := by
  have hp := refresh_pair I j
  have hm := integral_map hp.measurable.aemeasurable (f := f)
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at hm
  have hf := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  refine hm.trans ((integral_prod _ hf).trans (integral_congr_ae ?_))
  exact hf.prod_right_ae.mono fun _ hr ↦ integral_prod _ hr

theorem paymentAt_integral (A : Finset (Fin n)) {t v : ℝ} (ht : 0 ≤ t)
    (hv : v ∈ Icc t 1) (j : Fin n) :
    (∫ z, q.paymentAt A t v j z ∂sampleLaw I) =
      ∫ u in t..v, survival (A.erase j) t (q.rate I) u * q.payment I j u := by
  rw [integrate_pair I j (q.paymentAt_integrable I A t v j),
    intervalIntegral.integral_of_le hv.1]
  let F u := survival (A.erase j) t (q.rate I) u * q.payment I j u
  have he : (∫ u, (Ioc t v).indicator F u ∂dateLaw) = ∫ u in Ioc t v, F u := by
    rw [integral_indicator measurableSet_Ioc,dateLaw,
      Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc ht hv.2)]
  refine (integral_congr_ae ?_).trans he
  refine ae_of_all _ fun u ↦ ?_
  simp only [paymentAt,observeAt,Function.update_self]
  by_cases hu : u ∈ Ioc t v
  · have hu' : u ∈ Icc t 1 := ⟨hu.1.le,hu.2.trans hv.2⟩
    have H x := q.noHit_update A t u x j
    unfold observeAt at H
    simp only [H,hu,true_and,integral_mul_const,q.survival_eq I (A.erase j) ht hu',
      integral_const_mul,Set.indicator_of_mem hu,F,payment]
  simp only [hu,false_and,↓reduceIte,mul_zero,integral_zero,Set.indicator_of_notMem hu]

/-- Total ordinary payment if stopped at the first fixed qualification
in the window. For independent clocks the dates are distinct almost surely. -/
def firstPayment (A : Finset (Fin n)) (t v : ℝ) (z : Sample n) :=
  ∑ i ∈ A, q.paymentAt A t v i z

theorem firstPayment_integral (A : Finset (Fin n)) {t v : ℝ} (ht : 0 ≤ t)
    (hv : v ∈ Icc t 1) :
    (∫ z, q.firstPayment A t v z ∂sampleLaw I) =
      ∫ u in t..v, firstDensity A t (q.rate I) (q.payment I) u := by
  have hsub : Ioc t v ⊆ Ioc (0:ℝ) 1 := Set.Ioc_subset_Ioc ht hv.2
  have hT : t ∈ Icc (0:ℝ) 1 := ⟨ht,hv.1.trans hv.2⟩
  have hr (i) : IntervalIntegrable (q.rate I i) volume t 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.2).mpr
      (IntegrableOn.mono_set (q.rate_integrable I i) (Set.Ioc_subset_Ioc ht le_rfl))
  have hu : uIcc t v ⊆ uIcc t 1 := by
    rw [uIcc_of_le hv.1,uIcc_of_le hT.2]
    exact Icc_subset_Icc le_rfl hv.2
  unfold firstPayment firstDensity
  rw [integral_finsetSum _ (fun i _ ↦ q.paymentAt_integrable I A t v i),
    intervalIntegral.integral_finsetSum]
  · exact sum_congr rfl fun i _ ↦ q.paymentAt_integral I A ht hv i
  intro i _
  have hp : IntervalIntegrable (q.payment I i) volume t v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1).mpr
      (IntegrableOn.mono_set (q.payment_integrable I i) hsub)
  exact hp.continuousOn_mul ((survival_ac (fun j _ ↦ hr j)).mono hu).continuousOn

end Test
end ProphetSeparation.WidthBarrier
