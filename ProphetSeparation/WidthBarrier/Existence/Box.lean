module

public import ProphetSeparation.WidthBarrier.Existence.Truncate
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# Compact parameters for bounded running games

At a fixed positive mass cap, the unused mass sits at zero. Removing it on
decoding restores the strict positivity required of marks.
`represent` recovers every bounded game under the cap by decoding padded parameters.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real
namespace Capped

/-- A monetary quantity in the closed unit interval. -/
abbrev UnitPrice := Icc (0:ℝ) 1
/-- The sure price, drift and padded mark law. -/
abbrev Box := UnitPrice × UnitPrice × ProbabilityMeasure UnitPrice

variable (M : ℝ) (p : Box)

/-- The padded probability law on the real line. -/
def law : ProbabilityMeasure ℝ := p.2.2.map Subtype.val

/-- Restore the total intensity before deleting any zero marks. -/
def raw : Measure ℝ := ENNReal.ofReal M • (law p : Measure ℝ)

instance : IsFiniteMeasure (raw M p) := ⟨by simp [raw]⟩

theorem bounded : ∀ᵐ x ∂raw M p, x ∈ Icc (0:ℝ) 1 := by
  apply Measure.ae_smul_measure
  exact (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
    (ae_of_all _ fun x ↦ x.property)

/-- Read the padded law as a running game, discarding marks at zero. -/
def decode : RunningGame where
  a := p.1
  d := p.2.1
  Λ := (raw M p).restrict (Ioi 0)
  price := p.1.property.1
  drift := p.2.1.property.1
  finite := by infer_instance
  positive := ae_restrict_mem measurableSet_Ioi
  moment := (integrable_const (1:ℝ)).mono' measurable_id.aestronglyMeasurable
    ((ae_restrict_of_ae (bounded M p)).mono fun x hx ↦ by
      rw [id, Real.norm_of_nonneg hx.1]; exact hx.2)

theorem marks : ∀ᵐ c ∂(decode M p).Λ, c ≤ 1 :=
  ae_restrict_of_ae ((bounded M p).mono fun _ h ↦ h.2)

theorem rate (hM : 0 ≤ M) : (decode M p).rate ≤ M := by
  refine (ENNReal.toReal_mono (measure_ne_top (raw M p) univ)
    (Measure.restrict_le_self univ)).trans ?_
  simp [raw, ENNReal.toReal_ofReal hM]

theorem law_continuous : Continuous law :=
  (ProbabilityMeasure.continuous_map continuous_subtype_val).comp
    (continuous_snd.comp continuous_snd)

/-- Padding unused mass at zero gives an exact representation of a bounded game. -/
theorem represent (hM : 0 < M) (g : RunningGame) (hr : g.rate ≤ M)
    (ha : g.a ≤ 1) (hd : g.d ≤ 1) (hc : ∀ᵐ c ∂g.Λ, c ≤ 1) :
    ∃ p : Box, decode M p = g := by
  let m := ENNReal.ofReal M
  let d := m - g.Λ univ
  let ν := g.Λ + d • Measure.dirac (0:ℝ)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
  have ht : m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hl : g.Λ univ ≤ m := by
    have h := ENNReal.ofReal_le_ofReal hr
    rwa [RunningGame.rate, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have hu : ν univ = m := by
    simp [ν, d, add_tsub_cancel_of_le hl]
  let P : ProbabilityMeasure ℝ := ⟨m⁻¹ • ν, ⟨by
    rw [smul_apply, smul_eq_mul, hu, ENNReal.inv_mul_cancel hm ht]⟩⟩
  let f := projIcc (0:ℝ) 1 zero_le_one
  have hf : Measurable f := continuous_projIcc.measurable
  let q : Box := (⟨g.a,g.price,ha⟩,⟨g.d,g.drift,hd⟩,P.map f)
  have hs : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1 := by
    rw [ae_add_measure_iff]
    exact ⟨(g.positive.and hc).mono fun _ h ↦ ⟨h.1.le,h.2⟩, Measure.ae_smul_measure (by simp) d⟩
  have hp : (law q : Measure ℝ) = (P : Measure ℝ) := by
    change ((P : Measure ℝ).map f).map Subtype.val = _
    rw [Measure.map_map measurable_subtype_coe hf]
    have he : Subtype.val ∘ f =ᵐ[(P : Measure ℝ)] id :=
      Measure.ae_smul_measure (hs.mono fun x hx ↦ by simp [f, projIcc_of_mem _ hx]) _
    rw [Measure.map_congr he, Measure.map_id]
  have he : raw M q = ν := by
    rw [raw, hp]
    change m • (m⁻¹ • ν) = ν
    rw [smul_smul, ENNReal.mul_inv_cancel hm ht, one_smul]
  have hd0 : (Measure.dirac (0:ℝ)).restrict (Ioi 0) = 0 := by
    rw [Measure.restrict_eq_zero]; simp
  have heq : (raw M q).restrict (Ioi 0) = g.Λ := by
    rw [he]
    unfold ν
    rw [Measure.restrict_add, Measure.restrict_smul,
      hd0, smul_zero, add_zero, Measure.restrict_eq_self_of_ae_mem g.positive]
  refine ⟨q, ?_⟩
  unfold decode
  simp only [heq]
  rfl

end Capped
end ProphetSeparation.WidthBarrier
