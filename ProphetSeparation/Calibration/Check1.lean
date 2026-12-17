module

public import ProphetSeparation.Calibration.Mass1

/-!
# Certified row at residual knot 1/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins1p0_valid : bins1p0.all (fun a ↦ a.valid context1) = true := by
  decide +kernel

theorem bins1p1_valid : bins1p1.all (fun a ↦ a.valid context1) = true := by
  decide +kernel

theorem bins1p2_valid : bins1p2.all (fun a ↦ a.valid context1) = true := by
  decide +kernel

theorem bins1p3_valid : bins1p3.all (fun a ↦ a.valid context1) = true := by
  decide +kernel

theorem knot1 : AtKnot heights 1 := by
  refine ⟨context1, bins1, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins1, List.all_append, bins1p0_valid,
    bins1p1_valid,
    bins1p2_valid,
    bins1p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
