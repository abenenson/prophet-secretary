module

public import ProphetSeparation.Calibration.Mass24

/-!
# Certified row at residual knot 24/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins24p0_valid : bins24p0.all (fun a ↦ a.valid context24) = true := by
  decide +kernel

theorem bins24p1_valid : bins24p1.all (fun a ↦ a.valid context24) = true := by
  decide +kernel

theorem bins24p2_valid : bins24p2.all (fun a ↦ a.valid context24) = true := by
  decide +kernel

theorem bins24p3_valid : bins24p3.all (fun a ↦ a.valid context24) = true := by
  decide +kernel

theorem knot24 : AtKnot heights 24 := by
  refine ⟨context24, bins24, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins24, List.all_append, bins24p0_valid,
    bins24p1_valid,
    bins24p2_valid,
    bins24p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
