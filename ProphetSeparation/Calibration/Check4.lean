module

public import ProphetSeparation.Calibration.Mass4

/-!
# Certified row at residual knot 4/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins4p0_valid : bins4p0.all (fun a ↦ a.valid context4) = true := by
  decide +kernel

theorem bins4p1_valid : bins4p1.all (fun a ↦ a.valid context4) = true := by
  decide +kernel

theorem bins4p2_valid : bins4p2.all (fun a ↦ a.valid context4) = true := by
  decide +kernel

theorem bins4p3_valid : bins4p3.all (fun a ↦ a.valid context4) = true := by
  decide +kernel

theorem knot4 : AtKnot heights 4 := by
  refine ⟨context4, bins4, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins4, List.all_append, bins4p0_valid,
    bins4p1_valid,
    bins4p2_valid,
    bins4p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
