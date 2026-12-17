module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.Tactic.Linarith

/-!
# A Poisson maximum with an empty outcome

For a finite atomless intensity on positive marks the largest point has
density exp(−tail) against the intensity, with an atom at zero for an empty
sample. To verify the formula also for singular intensities, use the
cumulative mass as a coordinate.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Real Filter Set Topology

/-- The maximum of a Poisson sample, with zero for an empty sample. -/
def maximumLaw (μ : Measure ℝ) :=
  ENNReal.ofReal (exp (-μ.real univ)) • Measure.dirac 0 +
    μ.withDensity (fun c ↦ ENNReal.ofReal (exp (-μ.real (Ioi c))))

section Cumulative
variable (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]

private def mass (μ : Measure ℝ) (x : ℝ) := μ.real (Iic x)

private lemma mass_cont : Continuous (mass μ) := by
  have h := (integrable_const (μ := μ) (1:ℝ)).continuous_primitive 0
  unfold mass
  simpa [intervalIntegral.integral_const_of_cdf] using h.add_const (μ.real (Iic 0))

private lemma mass_range (hp : ∀ᵐ x ∂μ, 0 < x) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a < μ.real univ) : ∃ x, mass μ x = a := by
  have hz : mass μ 0 = 0 := by
    have h : μ (Iic 0) = 0 := by simpa [ae_iff,not_lt,Iic] using hp
    simp [mass,Measure.real,h]
  have ht : Tendsto (mass μ) atTop (𝓝 (μ.real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_Iic_atTop μ)
  obtain ⟨x,hx⟩ := (ht.eventually (lt_mem_nhds ha')).exists
  exact intermediate_value_univ 0 x (mass_cont μ) ⟨by rwa [hz], hx.le⟩

private lemma uniform_mass (hp : ∀ᵐ x ∂μ, 0 < x) :
    μ.map (mass μ) = volume.restrict (Ioc 0 (μ.real univ)) := by
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  have hi : Iic a ∩ Ioc (0:ℝ) (μ.real univ) = Ioc 0 (min a (μ.real univ)) := by
    ext; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
  rw [Measure.map_apply (mass_cont μ).measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic, hi, volume_Ioc, sub_zero]
  have hmono : Monotone (mass μ) := fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.mpr h)
  by_cases ha : a < 0
  · have he : mass μ ⁻¹' Iic a = ∅ :=
      eq_empty_of_forall_notMem fun x h ↦ ha.not_ge (le_trans measureReal_nonneg h)
    rw [he, measure_empty, ENNReal.ofReal_of_nonpos (le_trans (min_le_left _ _) ha.le)]
  by_cases hb : μ.real univ ≤ a
  · have he : mass μ ⁻¹' Iic a = univ :=
      eq_univ_of_forall fun _ ↦ le_trans (measureReal_mono (subset_univ _)) hb
    rw [he, min_eq_right hb, ofReal_measureReal (measure_ne_top μ _)]
  rw [min_eq_left (le_of_not_ge hb), ← ofReal_measureReal (measure_ne_top μ _)]
  apply congrArg ENNReal.ofReal
  refine le_antisymm ?_ ?_
  · by_contra! h
    obtain ⟨b,hab,hb'⟩ := exists_between (lt_min (lt_of_not_ge hb) h)
    obtain ⟨x,hx⟩ := mass_range μ hp ((le_of_not_gt ha).trans hab.le) (lt_min_iff.mp hb').1
    apply (lt_min_iff.mp hb').2.not_ge
    rw [← hx]
    refine measureReal_mono fun y hy ↦ ?_
    exact le_of_not_gt fun hxy ↦ hab.not_ge (hx.ge.trans ((hmono hxy.le).trans hy))
  obtain ⟨x,hx⟩ := mass_range μ hp (le_of_not_gt ha) (lt_of_not_ge hb)
  rw [← hx]
  exact measureReal_mono fun _ hy ↦ hmono hy

private lemma exp_integral (hp : ∀ᵐ x ∂μ, 0 < x) :
    ∫ c, exp (mass μ c) ∂μ = exp (μ.real univ) - 1 := by
  have h := integral_map (μ := μ) (mass_cont μ).measurable.aemeasurable
    (f := exp) continuous_exp.aestronglyMeasurable
  rw [uniform_mass μ hp, ← intervalIntegral.integral_of_le measureReal_nonneg, integral_exp,
    exp_zero] at h
  exact h.symm

omit [NullSingletonClass μ] in
private lemma tail_identity (c : ℝ) :
    exp (-μ.real (Ioi c)) = exp (-μ.real univ) * exp (mass μ c) := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, neg_sub, sub_eq_neg_add, Real.exp_add]
  rfl

private lemma lower_integral (hp : ∀ᵐ x ∂μ, 0 < x) {E : Set ℝ}
    (h : IsLowerSet E) (hm : MeasurableSet E) :
    ∫ c in E, exp (-μ.real (Ioi c)) ∂μ =
      exp (-μ.real univ) * (exp (μ.real E) - 1) := by
  have he : ∀ᵐ c ∂μ.restrict E, mass μ c = mass (μ.restrict E) c := by
    filter_upwards [ae_restrict_mem hm] with c hc
    unfold mass
    rw [measureReal_restrict_apply measurableSet_Iic,
      inter_eq_left.mpr (fun _ hx ↦ h hx hc)]
  have hi := exp_integral (μ.restrict E) (ae_restrict_of_ae hp)
  rw [measureReal_restrict_apply_univ] at hi
  simp_rw [tail_identity μ]
  rw [integral_const_mul, ← hi]
  exact congrArg _ (integral_congr_ae (he.mono fun _ hx ↦ congrArg exp hx))

omit [NullSingletonClass μ] in
theorem maxDensity_integrable :
    Integrable (fun c ↦ exp (-μ.real (Ioi c))) μ := by
  have h : Monotone fun c ↦ -μ.real (Ioi c) :=
    fun _ _ h ↦ neg_le_neg (measureReal_mono (Ioi_subset_Ioi h))
  refine Integrable.of_bound h.measurable.exp.aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact neg_nonpos.mpr measureReal_nonneg

private lemma maximumLaw_lower (hp : ∀ᵐ x ∂μ, 0 < x) {E : Set ℝ}
    (h : IsLowerSet E) (hm : MeasurableSet E) (h0 : 0 ∈ E) :
    maximumLaw μ E = ENNReal.ofReal (exp (μ.real E - μ.real univ)) := by
  have hi := (maxDensity_integrable μ).restrict (s := E)
  rw [maximumLaw, add_apply, smul_apply, Measure.dirac_apply_of_mem h0,
    smul_eq_mul, mul_one, withDensity_apply _ hm,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (exp_pos _).le),
    ← ENNReal.ofReal_add (exp_pos _).le (integral_nonneg fun _ ↦ (exp_pos _).le),
    lower_integral μ hp h hm, sub_eq_neg_add (μ.real E), exp_add]
  congr 1
  ring


/-- For finite positive real intensities, zero singleton masses imply
atomlessness. A cut at half the mass splits any positive-measure set. -/
theorem atomless_of_positive (hp : ∀ᵐ x ∂μ, 0 < x) : NoAtoms μ := by
  refine NoAtoms.mk' fun E _ he ↦ ?_
  have h : 0 < μ.real E := ENNReal.toReal_pos he.ne' (measure_ne_top _ _)
  have hh : μ.real E / 2 < (μ.restrict E).real univ := by
    rw [measureReal_restrict_apply_univ]
    exact half_lt_self h
  obtain ⟨x,hx⟩ := mass_range (μ.restrict E) (ae_restrict_of_ae hp) (half_pos h).le hh
  unfold mass at hx
  rw [measureReal_restrict_apply measurableSet_Iic] at hx
  refine ⟨Iic x ∩ E, inter_subset_right, ?_, ?_⟩
  · exact ENNReal.toReal_pos_iff.mp (hx.symm ▸ half_pos h : 0 < μ.real (Iic x ∩ E)) |>.1
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (show μ.real (Iic x ∩ E) < μ.real E from hx.trans_lt (half_lt_self h))

end Cumulative

variable (μ : Measure ℝ)

theorem singleton_null [NoAtoms μ] : NullSingletonClass μ :=
  ⟨fun _ ↦ nonpos_iff_eq_zero.mp (le_of_not_gt fun h ↦
    NoAtoms.not_isAtom _ (Measure.isAtom_singleton_iff.mpr h))⟩

variable [IsFiniteMeasure μ] [NoAtoms μ]

theorem maximumLaw_prob (hp : ∀ᵐ x ∂μ, 0 < x) : IsProbabilityMeasure (maximumLaw μ) := by
  let := singleton_null μ
  exact ⟨by simp [maximumLaw_lower μ hp isLowerSet_univ MeasurableSet.univ (mem_univ 0)]⟩

theorem maximumLaw_cdf (hp : ∀ᵐ x ∂μ, 0 < x) {x : ℝ} (hx : 0 ≤ x) :
    maximumLaw μ (Iic x) = ENNReal.ofReal (exp (-μ.real (Ioi x))) := by
  let := singleton_null μ
  rw [maximumLaw_lower μ hp (IsLowerSet.Iic x) measurableSet_Iic hx,
    ← compl_Iic, measureReal_compl measurableSet_Iic, neg_sub]

theorem maximumLaw_positive_mass (hp : ∀ᵐ x ∂μ, 0 < x) :
    (maximumLaw μ).real (Ioi 0) = 1 - exp (-μ.real univ) := by
  let := maximumLaw_prob μ hp
  have he : μ (Ioi 0) = μ univ := measure_congr (by
    filter_upwards [hp] with x hx
    simp [hx])
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, Measure.real,
    maximumLaw_cdf μ hp le_rfl, Measure.real, he, ENNReal.toReal_ofReal (exp_pos _).le]
  rfl

omit [IsFiniteMeasure μ] [NoAtoms μ] in
theorem maximumLaw_ae {p : ℝ → Prop} (h0 : p 0) (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂maximumLaw μ, p x :=
  ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure
    (by simp [h0] : ∀ᵐ x ∂Measure.dirac (0:ℝ), p x) _,
    (withDensity_absolutelyContinuous μ _).ae_le h⟩

end ProphetSeparation.WidthBarrier
