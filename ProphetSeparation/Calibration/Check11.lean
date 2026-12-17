module

public import ProphetSeparation.Calibration.Mass11

/-!
# Certified row at residual knot 11/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins11p0_valid : bins11p0.all (fun a ↦ a.valid context11) = true := by
  decide +kernel

theorem bins11p1_valid : bins11p1.all (fun a ↦ a.valid context11) = true := by
  decide +kernel

theorem bins11p2_valid : bins11p2.all (fun a ↦ a.valid context11) = true := by
  decide +kernel

theorem bins11p3_valid : bins11p3.all (fun a ↦ a.valid context11) = true := by
  decide +kernel

theorem knot11 : AtKnot heights 11 := by
  refine ⟨context11, bins11, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins11, List.all_append, bins11p0_valid,
    bins11p1_valid,
    bins11p2_valid,
    bins11p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
