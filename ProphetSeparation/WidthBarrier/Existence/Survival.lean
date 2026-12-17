module

public import ProphetSeparation.WidthBarrier.BaseGame
import Mathlib.Tactic.Linarith

/-!
# Survival in remaining time

The formulas `survives_pending`, `survives_rejected` and `survives_stopped` distinguish
the three cases. At the sure date itself survival still uses the pending formula.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Real MeasureTheory Set Filter Topology

/-- Survival between two remaining horizons at a fixed threshold trajectory. -/
def pathSurvival (g : RunningGame) (f : ℝ → ℝ) (l u : ℝ) :=
  Real.exp (-(∫ h in l..u, g.Λ.real (Ioi (f h))))

private lemma qualify_eq (g : RunningGame) (s t : ℝ) :
    (∫ c, accept g s t c ∂g.Λ) = g.Λ.real (Ioi (threshold g s t)) := by
  have he : accept g s t = (Ioi (threshold g s t)).indicator (fun _ ↦ (1:ℝ)) := by
    ext c
    simp only [accept, indicator, mem_Ioi]
  rw [he, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one]

private lemma before_eq (g : RunningGame) {x h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (hx : x ≤ h) :
    exposure g g.Λ (1-x) (1-h) = ∫ r in h..1, g.Λ.real (Ioi (g.Y r)) := by
  have he := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1-h)
    (fun r ↦ g.Λ.real (Ioi (g.Y r))) 1
  rw [sub_sub_cancel, sub_zero] at he
  rw [exposure, ← he]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (sub_nonneg.mpr hh.2)] at ht
  dsimp only
  rw [qualify_eq, threshold, ite_eq_left (ht.2.trans (sub_le_sub_left hx 1))]

/-- Survival while the sure offer is still due. -/
theorem survives_pending (g : RunningGame) {x h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (hx : x ≤ h) :
    survives g (1-x) (1-h) = pathSurvival g g.Y h 1 := by
  rw [survives, ite_eq_right (fun e ↦ (not_lt_of_ge (sub_le_sub_left hx 1)) e.1),
    before_eq g hh hx, pathSurvival]

/-- After the sure offer is rejected, the survival factors multiply. -/
theorem survives_rejected (g : RunningGame) {x h : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Icc (0:ℝ) x) (hr : g.a ≤ g.X x) :
    survives g (1-x) (1-h) = pathSurvival g g.Y x 1 * pathSurvival g g.X h x := by
  have hi := exposure_integrable g g.Λ (1-x) (1-x)
  have hj := hi.symm.trans (exposure_integrable g g.Λ (1-x) (1-h))
  have he := intervalIntegral.integral_comp_sub_left (a := 1-x) (b := 1-h)
    (fun r ↦ g.Λ.real (Ioi (g.X r))) 1
  rw [sub_sub_cancel, sub_sub_cancel] at he
  have hs : exposure g g.Λ (1-x) (1-h) =
      exposure g g.Λ (1-x) (1-x) + ∫ r in h..x, g.Λ.real (Ioi (g.X r)) := by
    rw [exposure, ← intervalIntegral.integral_add_adjacent_intervals hi hj, exposure, ← he]
    congr 1
    apply intervalIntegral.integral_congr_ae
    refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le (sub_le_sub_left hh.2 1)] at ht
    rw [qualify_eq, threshold, ite_eq_right (not_le.mpr ht.1)]
  rw [survives, sub_sub_cancel, ite_eq_right (fun e ↦ (not_lt_of_ge hr) e.2), hs,
    before_eq g hx le_rfl, neg_add, exp_add, pathSurvival, pathSurvival]

/-- Scheduled sure acceptance ends survival strictly after its date. -/
theorem survives_stopped (g : RunningGame) {x h : ℝ} (hh : h < x) (ha : g.X x < g.a) :
    survives g (1-x) (1-h) = 0 := by
  rw [survives, sub_sub_cancel, ite_eq_left ⟨sub_lt_sub_left hh 1, ha⟩]

end ProphetSeparation.WidthBarrier
