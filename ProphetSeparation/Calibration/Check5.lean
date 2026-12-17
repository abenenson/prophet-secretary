module

public import ProphetSeparation.Calibration.Mass5

/-!
# Certified row at residual knot 5/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins5p0_valid : bins5p0.all (fun a ↦ a.valid context5) = true := by
  decide +kernel

theorem bins5p1_valid : bins5p1.all (fun a ↦ a.valid context5) = true := by
  decide +kernel

theorem bins5p2_valid : bins5p2.all (fun a ↦ a.valid context5) = true := by
  decide +kernel

theorem bins5p3_valid : bins5p3.all (fun a ↦ a.valid context5) = true := by
  decide +kernel

theorem knot5 : AtKnot heights 5 := by
  refine ⟨context5, bins5, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins5, List.all_append, bins5p0_valid,
    bins5p1_valid,
    bins5p2_valid,
    bins5p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
