module

public import ProphetSeparation.Calibration.Mass15

/-!
# Certified row at residual knot 15/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins15p0_valid : bins15p0.all (fun a ↦ a.valid context15) = true := by
  decide +kernel

theorem bins15p1_valid : bins15p1.all (fun a ↦ a.valid context15) = true := by
  decide +kernel

theorem bins15p2_valid : bins15p2.all (fun a ↦ a.valid context15) = true := by
  decide +kernel

theorem bins15p3_valid : bins15p3.all (fun a ↦ a.valid context15) = true := by
  decide +kernel

theorem knot15 : AtKnot heights 15 := by
  refine ⟨context15, bins15, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins15, List.all_append, bins15p0_valid,
    bins15p1_valid,
    bins15p2_valid,
    bins15p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
