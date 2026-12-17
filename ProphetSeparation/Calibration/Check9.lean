module

public import ProphetSeparation.Calibration.Mass9

/-!
# Certified row at residual knot 9/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins9p0_valid : bins9p0.all (fun a ↦ a.valid context9) = true := by
  decide +kernel

theorem bins9p1_valid : bins9p1.all (fun a ↦ a.valid context9) = true := by
  decide +kernel

theorem bins9p2_valid : bins9p2.all (fun a ↦ a.valid context9) = true := by
  decide +kernel

theorem bins9p3_valid : bins9p3.all (fun a ↦ a.valid context9) = true := by
  decide +kernel

theorem knot9 : AtKnot heights 9 := by
  refine ⟨context9, bins9, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins9, List.all_append, bins9p0_valid,
    bins9p1_valid,
    bins9p2_valid,
    bins9p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
