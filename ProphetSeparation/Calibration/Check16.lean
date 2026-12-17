module

public import ProphetSeparation.Calibration.Mass16

/-!
# Certified row at residual knot 16/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins16p0_valid : bins16p0.all (fun a ↦ a.valid context16) = true := by
  decide +kernel

theorem bins16p1_valid : bins16p1.all (fun a ↦ a.valid context16) = true := by
  decide +kernel

theorem bins16p2_valid : bins16p2.all (fun a ↦ a.valid context16) = true := by
  decide +kernel

theorem bins16p3_valid : bins16p3.all (fun a ↦ a.valid context16) = true := by
  decide +kernel

theorem knot16 : AtKnot heights 16 := by
  refine ⟨context16, bins16, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins16, List.all_append, bins16p0_valid,
    bins16p1_valid,
    bins16p2_valid,
    bins16p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
