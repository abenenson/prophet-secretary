module

public import ProphetSeparation.Calibration.Mass10

/-!
# Certified row at residual knot 10/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins10p0_valid : bins10p0.all (fun a ↦ a.valid context10) = true := by
  decide +kernel

theorem bins10p1_valid : bins10p1.all (fun a ↦ a.valid context10) = true := by
  decide +kernel

theorem bins10p2_valid : bins10p2.all (fun a ↦ a.valid context10) = true := by
  decide +kernel

theorem bins10p3_valid : bins10p3.all (fun a ↦ a.valid context10) = true := by
  decide +kernel

theorem knot10 : AtKnot heights 10 := by
  refine ⟨context10, bins10, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins10, List.all_append, bins10p0_valid,
    bins10p1_valid,
    bins10p2_valid,
    bins10p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
