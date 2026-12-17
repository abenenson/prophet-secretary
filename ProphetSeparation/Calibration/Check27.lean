module

public import ProphetSeparation.Calibration.Mass27

/-!
# Certified row at residual knot 27/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins27p0_valid : bins27p0.all (fun a ↦ a.valid context27) = true := by
  decide +kernel

theorem bins27p1_valid : bins27p1.all (fun a ↦ a.valid context27) = true := by
  decide +kernel

theorem bins27p2_valid : bins27p2.all (fun a ↦ a.valid context27) = true := by
  decide +kernel

theorem bins27p3_valid : bins27p3.all (fun a ↦ a.valid context27) = true := by
  decide +kernel

theorem knot27 : AtKnot heights 27 := by
  refine ⟨context27, bins27, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins27, List.all_append, bins27p0_valid,
    bins27p1_valid,
    bins27p2_valid,
    bins27p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
