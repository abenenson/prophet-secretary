module

public import ProphetSeparation.Calibration.Mass28

/-!
# Certified row at residual knot 28/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins28p0_valid : bins28p0.all (fun a ↦ a.valid context28) = true := by
  decide +kernel

theorem bins28p1_valid : bins28p1.all (fun a ↦ a.valid context28) = true := by
  decide +kernel

theorem bins28p2_valid : bins28p2.all (fun a ↦ a.valid context28) = true := by
  decide +kernel

theorem bins28p3_valid : bins28p3.all (fun a ↦ a.valid context28) = true := by
  decide +kernel

theorem knot28 : AtKnot heights 28 := by
  refine ⟨context28, bins28, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins28, List.all_append, bins28p0_valid,
    bins28p1_valid,
    bins28p2_valid,
    bins28p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
