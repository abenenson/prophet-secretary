module

public import ProphetSeparation.Calibration.Blend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Availability and the true clock tariff

The ratio W of the nominal tariff to the upper speed has a
prefix comparison. Multiplication by any decreasing nonnegative
speed preserves that comparison. The weighted residual and the
common deficit charge then sum to a fixed availability.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Clock Slice intervalIntegral

/-- The actual time weight attached to a fixed ratio. -/
def adjusted (W : ℝ → ℝ) (D : Drift) (z : ℝ) := W z * D.flow z

/-- Clock deficit, independent of the score and rank. -/
def missing (D E : Drift) (z : ℝ) := D.flow z - E.flow z

/-- Total availability from the nominal curves. -/
def availability (C W : ℝ → ℝ) := areaTo C 1 * (1 / (720 / 1000)) - areaTo W 1

/-- The nominal time data needed by the price comparison. -/
structure Plan (D : Drift) (C W : ℝ → ℝ) : Prop where
  match_speed : ∀ z ∈ Icc (0 : ℝ) 1, D.G z = upper z
  cap : D.T 1 - 1 ≤ budget
  short : D.T (1 / 32) < 1
  cont : Continuous C
  anti : AntitoneOn C (Icc 0 1)
  tariff : Tariff W
  factor : ∀ z ∈ Icc (0 : ℝ) 1, C z = W z * D.flow z

variable {D E : Drift} {C W : ℝ → ℝ}
variable {n : ℕ} {I : Instance n} {hn : 0 < n} (s : Schedule I (priority hn) (720 / 1000))

theorem Tariff.adjust (h : Tariff W) (E : Drift) : Tariff (adjusted W E) := by
  have hG (z : ℝ) (hz : 0 ≤ z) : 0 ≤ E.flow z := by
    rw [Drift.flow, max_eq_left hz]
    exact (E.bounds z hz).1
  have hc : Continuous (adjusted W E) := h.cont.mul E.flow_cont
  refine ⟨hc, fun z hz ↦ mul_nonneg (h.nonneg z hz) (hG z hz.1), ?_⟩
  intro z hz
  have ht : Continuous (fun t ↦ t * W t) := continuous_id.mul h.cont
  have hu : (∫ t in (0 : ℝ)..z, t * W t * E.flow z) ≤
      ∫ t in (0 : ℝ)..z, t * adjusted W E t := by
    refine integral_mono_on hz.1 ((ht.intervalIntegrable _ _).mul_const _)
      ((continuous_id.mul hc).intervalIntegrable _ _) ?_
    intro t ht'
    have hm : E.flow z ≤ E.flow t := by
      rw [Drift.flow, Drift.flow, max_eq_left hz.1, max_eq_left ht'.1]
      exact E.anti ht'.1 hz.1 ht'.2
    dsimp only [adjusted]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hm
      (mul_nonneg ht'.1 (h.nonneg _ ⟨ht'.1, ht'.2.trans hz.2⟩))
  rw [integral_mul_const] at hu
  have he := mul_le_mul_of_nonneg_right (h.average z hz) (hG z hz.1)
  unfold areaTo at *
  unfold adjusted at *
  linarith only [he, hu]

theorem missing_cont (D E : Drift) : Continuous (missing D E) :=
  D.flow_cont.sub E.flow_cont

namespace Plan

variable (h : Plan D C W)
include h

theorem savings (ht : 1 ≤ ∫ z in (0 : ℝ)..1, speed s z) : Saving (missing D (actual s)) := by
  refine ⟨missing_cont _ _, ?_, ?_⟩
  · intro z hz
    unfold missing Drift.flow
    rw [max_eq_left hz.1, h.match_speed z hz]
    exact sub_nonneg.mpr (speed_le_upper s hz)
  have he : areaTo (missing D (actual s)) 1 = D.T 1 - (actual s).T 1 := by
    rw [D.T_flow zero_le_one, (actual s).T_flow zero_le_one]
    exact integral_sub (D.flow_cont.intervalIntegrable _ _)
      ((actual s).flow_cont.intervalIntegrable _ _)
  rw [he, (actual s).integral _ zero_le_one]
  exact (sub_le_sub_left ht _).trans h.cap

theorem available :
    availability C W = (∫ z in (0 : ℝ)..1, adjusted W (actual s) z * residual s z) +
      areaTo (fun z ↦ base W z * missing D (actual s) z) 1 := by
  have hc := (h.tariff.adjust (actual s)).cont
  have hr := (hc.continuousOn (s := Icc 0 1)).mul ((residual_cont s).mono Icc_subset_Ici_self)
  have hm : Continuous (fun z ↦ base W z * missing D (actual s) z) :=
    (h.tariff.cont.mul continuous_const).mul (missing_cont _ _)
  rw [availability, areaTo, areaTo, areaTo, ← integral_mul_const,
    ← integral_sub ((h.cont.intervalIntegrable _ _).mul_const _) (h.tariff.cont.intervalIntegrable _ _),
    ← integral_add (f := fun z ↦ adjusted W (actual s) z * residual s z)
      (hr.intervalIntegrable_of_Icc zero_le_one) (hm.intervalIntegrable _ _)]
  apply integral_congr
  rw [uIcc_of_le zero_le_one]
  intro z hz
  dsimp only [base, adjusted, missing]
  rw [h.factor z hz, show (actual s).flow z = speed s z by
    rw [Drift.flow, max_eq_left hz.1]; rfl]
  linarith only [congrArg (fun v ↦ W z * v) (speed_residual s z)]

end Plan

end ProphetSeparation.Calibration
