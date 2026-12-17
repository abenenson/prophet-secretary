module

public import ProphetSeparation.WidthBarrier.Reference
import Mathlib.Tactic.Linarith

/-!
# Resampling future observations

A future label receives a fresh mark and a fresh uniform date in the remaining
interval. The product law is invariant, even when the cutoff is the date of
one particular label. The observation at the cutoff is retained.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set

variable {n : ℕ} {t : ℝ}


private def zip {α : Type} [MeasurableSpace α] :
    ((Fin n → α) × (Fin n → α)) ≃ᵐ (Fin n → α × α) where
  toFun x i := (x.1 i,x.2 i)
  invFun z := (fun i ↦ (z i).1,fun i ↦ (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun x : (Fin n → α) × (Fin n → α) ↦ fun i ↦ (x.1 i,x.2 i))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Fin n → α × α ↦ (fun i ↦ (z i).1,fun i ↦ (z i).2))
    fun_prop

private theorem zip_preserving {α : Type} [MeasurableSpace α]
    (μ ν : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving zip ((Measure.pi μ).prod (Measure.pi ν))
      (Measure.pi fun i ↦ (μ i).prod (ν i)) := by
  refine ⟨zip.measurable,(Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_prod)
    (fun _ ↦ isPiSystem_prod) (fun i ↦ (μ i).toFiniteSpanningSetsIn.prod
      (ν i).toFiniteSpanningSetsIn) ?_).symm⟩
  intro s hs
  choose a ha b hb he using hs
  have hm (i) : MeasurableSet (s i) := by
    rw [← he i]
    exact MeasurableSet.prod (ha i) (hb i)
  have h : zip ⁻¹' univ.pi s = univ.pi a ×ˢ univ.pi b := by
    ext x
    simp [zip,← funext he,mem_pi,forall_and]
  rw [Measure.map_apply zip.measurable (.univ_pi hm),h,Measure.prod_prod,
    Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← he i,Measure.prod_prod]

theorem average_future (t : ℝ) (f : ℝ → ℝ) :
    (1-t) * (∫ y, f (t + (1-t)*y) ∂dateLaw) = ∫ y in t..1, f y := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1) f (1-t) t
  rw [intervalIntegral.integral_of_le zero_le_one,smul_eq_mul,mul_zero,add_zero,
    mul_one, add_sub_cancel] at h
  exact h

private lemma affine_mass (ht : t ∈ Icc (0:ℝ) 1) (s : Set ℝ) (hs : MeasurableSet s) :
    dateLaw.real (Ioi t) * dateLaw.real ((fun y ↦ t + (1-t)*y) ⁻¹' s) =
      dateLaw.real (s ∩ Ioi t) := by
  have h : Ioi t ∩ Ioc (0:ℝ) 1 = Ioc t 1 := by
    ext x
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,ht.1.trans_lt h.1,h.2⟩⟩
  have he := average_future t (s.indicator 1)
  rw [intervalIntegral.integral_of_le ht.2, integral_indicator_one hs,
    measureReal_restrict_apply hs] at he
  have hm : Measurable fun y : ℝ ↦ t+(1-t)*y := by fun_prop
  rw [dateLaw, measureReal_restrict_apply measurableSet_Ioi,h,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr ht.2),measureReal_restrict_apply (hs.inter measurableSet_Ioi),
    inter_assoc,h,← integral_indicator_one (hm hs)]
  exact he

private def freshPair (t : ℝ) (p : (ℝ × ℝ) × ℝ × ℝ) : ℝ × ℝ :=
  if t < p.1.1 then (t+(1-t)*p.2.1,p.2.2) else p.1

private lemma freshPair_preserving (ht : t ∈ Icc (0:ℝ) 1) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    let μ := dateLaw.prod ν
    MeasurePreserving (freshPair t) (μ.prod μ) μ := by
  have hm : Measurable (freshPair t) := by
    unfold freshPair
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst)
      (by fun_prop) measurable_fst
  refine ⟨hm,(Measure.prod_eq fun s v hs hv ↦ ?_).symm⟩
  let f (y : ℝ) := t + (1-t)*y
  have hf : Measurable f := by unfold f; fun_prop
  have he : freshPair t ⁻¹' (s ×ˢ v) =
      ((Ioi t ×ˢ univ) ×ˢ ((f ⁻¹' s) ×ˢ v)) ∪ (((s \ Ioi t) ×ˢ v) ×ˢ univ) := by
    ext p
    by_cases h : t < p.1.1 <;> simp [freshPair,h,f]
  have hd : Disjoint ((Ioi t ×ˢ (univ : Set ℝ)) ×ˢ ((f ⁻¹' s) ×ˢ v))
      (((s \ Ioi t) ×ˢ v) ×ˢ univ) :=
    disjoint_left.mpr fun _ h g ↦ g.1.1.2 h.1.1
  rw [Measure.map_apply hm (hs.prod hv),he,← Measure.prod_prod]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simp only [← measureReal_def,
    measureReal_union (μ := (dateLaw.prod ν).prod (dateLaw.prod ν)) hd
      (((hs.diff measurableSet_Ioi).prod hv).prod
    MeasurableSet.univ),measureReal_prod_prod,probReal_univ,mul_one,← mul_assoc,
    show dateLaw.real (Ioi t) * dateLaw.real (f ⁻¹' s) = _ from affine_mass ht s hs,
    ← add_mul,measureReal_inter_add_sdiff (μ := dateLaw) (s := s) measurableSet_Ioi]

/-- Future clocks are uniform on the remaining interval. Labels at or before
the cutoff retain both coordinates. -/
def renew (t : ℝ) (z y : Sample n) : Sample n :=
  (fun i ↦ if t < z.1 i then futureDates t y.1 i else z.1 i,
   fun i ↦ if t < z.1 i then y.2 i else z.2 i)

theorem renew_measurable {α : Type} [MeasurableSpace α] {u : α → ℝ} {z y : α → Sample n}
    (hu : Measurable u) (hz : Measurable z) (hy : Measurable y) :
    Measurable fun x ↦ renew (u x) (z x) (y x) := by
  unfold renew futureDates
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i <;>
    exact Measurable.ite (measurableSet_lt hu ((measurable_pi_apply i).comp hz.fst))
      (by fun_prop) (by fun_prop)

variable (I : General.Instance n)

theorem renew_preserving (ht : t ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (fun p : Sample n × Sample n ↦ renew t p.1 p.2)
      ((sampleLaw I).prod (sampleLaw I)) (sampleLaw I) := by
  let μ := fun i ↦ dateLaw.prod (I.law i)
  have hz := zip_preserving (fun _ ↦ dateLaw) I.law
  have h := hz.symm.comp
    ((measurePreserving_pi _ _ (fun i ↦ freshPair_preserving ht (I.law i))).comp
    ((zip_preserving μ μ).comp (hz.prod hz)))
  convert! h using 1
  ext p i <;> simp [renew,futureDates,zip,freshPair] <;> split <;> rfl

private lemma dependent_prod {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {ρ : Measure γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {f : α → β → γ} (hm : Measurable (Function.uncurry f))
    (h : ∀ᵐ a ∂μ, MeasurePreserving (f a) ν ρ) :
    MeasurePreserving (fun p : α × β ↦ (p.1,f p.1 p.2)) (μ.prod ν) (μ.prod ρ) := by
  have hm' : Measurable (fun p : α × β ↦ (p.1,f p.1 p.2)) := measurable_fst.prodMk hm
  refine ⟨hm',?_⟩
  ext s hs
  rw [Measure.map_apply hm' hs, Measure.prod_apply (hm' hs),Measure.prod_apply hs]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with a ha
  exact ha.measure_preimage (measurable_prodMk_left hs).nullMeasurableSet

theorem renew_at_preserving (j : Fin n) :
    MeasurePreserving (fun p : Sample n × Sample n ↦ renew (p.1.1 j) p.1 p.2)
      ((sampleLaw I).prod (sampleLaw I)) (sampleLaw I) := by
  have h : ∀ᵐ t ∂dateLaw, MeasurePreserving (fun p : Sample n × Sample n ↦ renew t p.1 p.2)
      ((sampleLaw I).prod (sampleLaw I)) (sampleLaw I) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht
    exact renew_preserving I (Ioc_subset_Icc_self ht)
  have hp := dependent_prod
    (renew_measurable measurable_fst measurable_snd.fst measurable_snd.snd) h
  have h₁ := ((observeAt_preserving I j).prod (MeasurePreserving.id (sampleLaw I))).comp
    ((measurePreserving_prodAssoc (I.law j) (dateLaw.prod (sampleLaw I)) (sampleLaw I)).symm.comp
      ((MeasurePreserving.id _).prod (measurePreserving_prodAssoc dateLaw
        (sampleLaw I) (sampleLaw I)).symm))
  have h₂ := (observeAt_preserving I j).comp ((MeasurePreserving.id (I.law j)).prod hp)
  have hm : Measurable (fun p : Sample n × Sample n ↦ renew (p.1.1 j) p.1 p.2) :=
    renew_measurable ((measurable_pi_apply j).comp measurable_fst.fst)
      measurable_fst measurable_snd
  refine ⟨hm,?_⟩
  rw [← h₁.map_eq, Measure.map_map hm h₁.measurable]
  convert! h₂.map_eq using 2
  ext ⟨v,t,z,y⟩ i <;> by_cases hi : i = j <;>
    simp [renew,observeAt,hi,Function.update_of_ne,MeasurableEquiv.prodAssoc]

end ProphetSeparation.WidthBarrier
