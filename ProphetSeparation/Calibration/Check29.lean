module

public import ProphetSeparation.Calibration.Mass29

/-!
# Certified row at residual knot 29/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins29p0_valid : bins29p0.all (fun a ↦ a.valid context29) = true := by
  decide +kernel

theorem bins29p1_valid : bins29p1.all (fun a ↦ a.valid context29) = true := by
  decide +kernel

theorem bins29p2_valid : bins29p2.all (fun a ↦ a.valid context29) = true := by
  decide +kernel

theorem bins29p3_valid : bins29p3.all (fun a ↦ a.valid context29) = true := by
  decide +kernel

theorem knot29 : AtKnot heights 29 := by
  refine ⟨context29, bins29, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins29, List.all_append, bins29p0_valid,
    bins29p1_valid,
    bins29p2_valid,
    bins29p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
