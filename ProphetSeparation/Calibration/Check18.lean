module

public import ProphetSeparation.Calibration.Mass18

/-!
# Certified row at residual knot 18/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins18p0_valid : bins18p0.all (fun a ↦ a.valid context18) = true := by
  decide +kernel

theorem bins18p1_valid : bins18p1.all (fun a ↦ a.valid context18) = true := by
  decide +kernel

theorem bins18p2_valid : bins18p2.all (fun a ↦ a.valid context18) = true := by
  decide +kernel

theorem bins18p3_valid : bins18p3.all (fun a ↦ a.valid context18) = true := by
  decide +kernel

theorem knot18 : AtKnot heights 18 := by
  refine ⟨context18, bins18, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins18, List.all_append, bins18p0_valid,
    bins18p1_valid,
    bins18p2_valid,
    bins18p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
