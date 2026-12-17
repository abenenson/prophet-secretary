module

public import ProphetSeparation.Calibration.Mass6

/-!
# Certified row at residual knot 6/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins6p0_valid : bins6p0.all (fun a ↦ a.valid context6) = true := by
  decide +kernel

theorem bins6p1_valid : bins6p1.all (fun a ↦ a.valid context6) = true := by
  decide +kernel

theorem bins6p2_valid : bins6p2.all (fun a ↦ a.valid context6) = true := by
  decide +kernel

theorem bins6p3_valid : bins6p3.all (fun a ↦ a.valid context6) = true := by
  decide +kernel

theorem knot6 : AtKnot heights 6 := by
  refine ⟨context6, bins6, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins6, List.all_append, bins6p0_valid,
    bins6p1_valid,
    bins6p2_valid,
    bins6p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
