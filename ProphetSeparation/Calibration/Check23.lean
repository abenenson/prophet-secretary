module

public import ProphetSeparation.Calibration.Mass23

/-!
# Certified row at residual knot 23/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins23p0_valid : bins23p0.all (fun a ↦ a.valid context23) = true := by
  decide +kernel

theorem bins23p1_valid : bins23p1.all (fun a ↦ a.valid context23) = true := by
  decide +kernel

theorem bins23p2_valid : bins23p2.all (fun a ↦ a.valid context23) = true := by
  decide +kernel

theorem bins23p3_valid : bins23p3.all (fun a ↦ a.valid context23) = true := by
  decide +kernel

theorem knot23 : AtKnot heights 23 := by
  refine ⟨context23, bins23, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins23, List.all_append, bins23p0_valid,
    bins23p1_valid,
    bins23p2_valid,
    bins23p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
