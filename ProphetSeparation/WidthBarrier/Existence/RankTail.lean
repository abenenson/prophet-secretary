module

public import ProphetSeparation.WidthBarrier.Existence.RankFlow
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tail integral for sorted premiums

The rank superlevel sets are initial intervals modulo null endpoints.
`premium` integrates their lengths against the first-arrival law and
`benchmark` identifies the resulting shift of the prophet value.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real
namespace RankTransfer

variable (R : RankStream) {e : ℝ} (he : 0 < e)

/-- Density of the lowest occupied rank on its finite support. -/
def density (x : ℝ) := ENNReal.ofReal (exp (-x))

/-- Rank measure weighted by the first-arrival density. -/
def weighted := (ranks R).withDensity density

theorem initial (z : ℝ) : ∃ t : ℝ, 0 ≤ t ∧
    ({x | z < R.b x} ∩ Ioo 0 R.P) =ᵐ[volume] Ioc 0 t := by
  let s := insert 0 ({x | z < R.b x} ∩ Ioo 0 R.P)
  have h0 : 0 ∈ s := mem_insert _ _
  have hb : BddAbove s := by
    refine ⟨R.P, fun x hx ↦ ?_⟩
    rcases hx with rfl | hx
    · exact R.rate_nonneg
    exact hx.2.2.le
  refine ⟨sSup s, le_csSup hb h0, ?_⟩
  filter_upwards [show Ioo (0:ℝ) (sSup s) =ᵐ[volume] Ioc 0 (sSup s) from Ioo_ae_eq_Ioc]
    with x hx
  constructor
  · intro h
    exact ⟨h.2.1, le_csSup hb (Or.inr h)⟩
  intro h
  have hx' : x ∈ Ioo 0 (sSup s) := hx.mpr h
  obtain ⟨y,hy,hl⟩ := exists_lt_of_lt_csSup ⟨_,h0⟩ hx'.2
  rcases hy with rfl | hy
  · exact absurd hl hx'.1.not_gt
  have hi : x ∈ Ioo 0 R.P := ⟨hx'.1,hl.trans hy.2.2⟩
  exact ⟨lt_of_lt_of_le hy.1 (R.sorted hi hy.2 hl.le),hi⟩

theorem density_meas : Measurable density :=
  measurable_id'.neg.exp.ennreal_ofReal

theorem density_finite (x : ℝ) : density x < ⊤ := ENNReal.ofReal_lt_top

theorem density_real (x : ℝ) : (density x).toReal = exp (-x) :=
  ENNReal.toReal_ofReal (exp_pos _).le

theorem tail (z : ℝ) :
    (weighted R).real {x | z < R.b x} = 1 - exp (-((ranks R).real {x | z < R.b x})) := by
  obtain ⟨t,ht,he⟩ := initial R z
  have hn : (ranks R).real {x | z < R.b x} = t := by
    rw [Measure.real, ranks, Measure.restrict_apply' measurableSet_Ioo, measure_congr he]
    exact (volume_real_Ioc (a := 0) (b := t)).trans (by rw [sub_zero, max_eq_left ht])
  have h1 : (weighted R).real {x | z < R.b x} = ∫ _ in {x | z < R.b x}, (1:ℝ) ∂weighted R := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [hn, h1, weighted, setIntegral_withDensity_eq_setIntegral_toReal_smul'
    _ density_meas (ae_of_all _ density_finite)]
  simp only [density_real, smul_eq_mul, mul_one, ranks,
    Measure.restrict_restrict' measurableSet_Ioo, Measure.restrict_congr_set he]
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_comp_neg,
    integral_exp, neg_zero, exp_zero]

/-- Layer cake for a sorted premium, allowing integrable singularities at zero. -/
theorem premium :
    (∫ z in (0:ℝ)..R.P, R.b z * exp (-z)) =
      ∫ u in Ioi (0:ℝ), 1 - exp (-((ranks R).real {x | u < R.b x})) := by
  have hi : Integrable R.b (weighted R) := by
    rw [weighted, integrable_withDensity_iff_integrable_smul' density_meas
      (ae_of_all _ density_finite)]
    simp only [density_real, smul_eq_mul]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le R.rate_nonneg).mp
      (R.finite.continuousOn_mul (by fun_prop))
  have hn : 0 ≤ᵐ[weighted R] R.b :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem measurableSet_Ioo).mono R.premium_nonneg)
  have eq := hi.integral_eq_integral_meas_lt hn
  rw [weighted, integral_withDensity_eq_integral_toReal_smul density_meas
    (ae_of_all _ density_finite)] at eq
  rw [intervalIntegral.integral_of_le R.rate_nonneg, integral_Ioc_eq_integral_Ioo]
  simp_rw [← tail R]
  simpa only [density_real, smul_eq_mul, mul_comm (exp _) _, ranks, weighted] using eq

theorem benchmark : (game R he).benchmark = R.benchmark + e := by
  have ht (z : ℝ) : (game R he).Λ.real (Ioi ((R.a+e)+z)) =
      (ranks R).real {x | z < R.b x} := by
    simp only [game, Measure.real, Measure.map_apply_of_aemeasurable
      (offer_int R e).aemeasurable measurableSet_Ioi]
    have hp : offer R e ⁻¹' Ioi (R.a+e+z) = {x | z < R.b x} := by ext; simp [offer]
    rw [hp]
  change 0 + (R.a + e) + (∫ z in Ioi (R.a+e), 1 - exp (-((game R he).Λ.real (Ioi z)))) =
    R.benchmark + e
  rw [shift_tail, RankStream.benchmark, premium]
  simp_rw [ht]
  ring

end RankTransfer
end ProphetSeparation.WidthBarrier
