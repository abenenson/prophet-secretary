module

public import ProphetSeparation.Calibration.Mass17

/-!
# Certified row at residual knot 17/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins17p0_valid : bins17p0.all (fun a ↦ a.valid context17) = true := by
  decide +kernel

theorem bins17p1_valid : bins17p1.all (fun a ↦ a.valid context17) = true := by
  decide +kernel

theorem bins17p2_valid : bins17p2.all (fun a ↦ a.valid context17) = true := by
  decide +kernel

theorem bins17p3_valid : bins17p3.all (fun a ↦ a.valid context17) = true := by
  decide +kernel

theorem knot17 : AtKnot heights 17 := by
  refine ⟨context17, bins17, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins17, List.all_append, bins17p0_valid,
    bins17p1_valid,
    bins17p2_valid,
    bins17p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
