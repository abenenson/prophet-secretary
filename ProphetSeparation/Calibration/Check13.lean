module

public import ProphetSeparation.Calibration.Mass13

/-!
# Certified row at residual knot 13/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins13p0_valid : bins13p0.all (fun a ↦ a.valid context13) = true := by
  decide +kernel

theorem bins13p1_valid : bins13p1.all (fun a ↦ a.valid context13) = true := by
  decide +kernel

theorem bins13p2_valid : bins13p2.all (fun a ↦ a.valid context13) = true := by
  decide +kernel

theorem bins13p3_valid : bins13p3.all (fun a ↦ a.valid context13) = true := by
  decide +kernel

theorem knot13 : AtKnot heights 13 := by
  refine ⟨context13, bins13, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins13, List.all_append, bins13p0_valid,
    bins13p1_valid,
    bins13p2_valid,
    bins13p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
