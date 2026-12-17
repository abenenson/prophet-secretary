module

public import ProphetSeparation.Calibration.Mass31

/-!
# Certified row at residual knot 31/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins31p0_valid : bins31p0.all (fun a ↦ a.valid context31) = true := by
  decide +kernel

theorem bins31p1_valid : bins31p1.all (fun a ↦ a.valid context31) = true := by
  decide +kernel

theorem bins31p2_valid : bins31p2.all (fun a ↦ a.valid context31) = true := by
  decide +kernel

theorem bins31p3_valid : bins31p3.all (fun a ↦ a.valid context31) = true := by
  decide +kernel

theorem knot31 : AtKnot heights 31 := by
  refine ⟨context31, bins31, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins31, List.all_append, bins31p0_valid,
    bins31p1_valid,
    bins31p2_valid,
    bins31p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
