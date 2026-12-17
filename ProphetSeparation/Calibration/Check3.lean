module

public import ProphetSeparation.Calibration.Mass3

/-!
# Certified row at residual knot 3/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins3p0_valid : bins3p0.all (fun a ↦ a.valid context3) = true := by
  decide +kernel

theorem bins3p1_valid : bins3p1.all (fun a ↦ a.valid context3) = true := by
  decide +kernel

theorem bins3p2_valid : bins3p2.all (fun a ↦ a.valid context3) = true := by
  decide +kernel

theorem bins3p3_valid : bins3p3.all (fun a ↦ a.valid context3) = true := by
  decide +kernel

theorem knot3 : AtKnot heights 3 := by
  refine ⟨context3, bins3, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins3, List.all_append, bins3p0_valid,
    bins3p1_valid,
    bins3p2_valid,
    bins3p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
