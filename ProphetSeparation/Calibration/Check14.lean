module

public import ProphetSeparation.Calibration.Mass14

/-!
# Certified row at residual knot 14/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins14p0_valid : bins14p0.all (fun a ↦ a.valid context14) = true := by
  decide +kernel

theorem bins14p1_valid : bins14p1.all (fun a ↦ a.valid context14) = true := by
  decide +kernel

theorem bins14p2_valid : bins14p2.all (fun a ↦ a.valid context14) = true := by
  decide +kernel

theorem bins14p3_valid : bins14p3.all (fun a ↦ a.valid context14) = true := by
  decide +kernel

theorem knot14 : AtKnot heights 14 := by
  refine ⟨context14, bins14, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins14, List.all_append, bins14p0_valid,
    bins14p1_valid,
    bins14p2_valid,
    bins14p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
