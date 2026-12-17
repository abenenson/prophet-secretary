module

public import ProphetSeparation.Calibration.Mass12

/-!
# Certified row at residual knot 12/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins12p0_valid : bins12p0.all (fun a ↦ a.valid context12) = true := by
  decide +kernel

theorem bins12p1_valid : bins12p1.all (fun a ↦ a.valid context12) = true := by
  decide +kernel

theorem bins12p2_valid : bins12p2.all (fun a ↦ a.valid context12) = true := by
  decide +kernel

theorem bins12p3_valid : bins12p3.all (fun a ↦ a.valid context12) = true := by
  decide +kernel

theorem knot12 : AtKnot heights 12 := by
  refine ⟨context12, bins12, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins12, List.all_append, bins12p0_valid,
    bins12p1_valid,
    bins12p2_valid,
    bins12p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
