module

public import ProphetSeparation.Calibration.Mass7

/-!
# Certified row at residual knot 7/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins7p0_valid : bins7p0.all (fun a ↦ a.valid context7) = true := by
  decide +kernel

theorem bins7p1_valid : bins7p1.all (fun a ↦ a.valid context7) = true := by
  decide +kernel

theorem bins7p2_valid : bins7p2.all (fun a ↦ a.valid context7) = true := by
  decide +kernel

theorem bins7p3_valid : bins7p3.all (fun a ↦ a.valid context7) = true := by
  decide +kernel

theorem knot7 : AtKnot heights 7 := by
  refine ⟨context7, bins7, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins7, List.all_append, bins7p0_valid,
    bins7p1_valid,
    bins7p2_valid,
    bins7p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
