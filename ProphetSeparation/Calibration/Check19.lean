module

public import ProphetSeparation.Calibration.Mass19

/-!
# Certified row at residual knot 19/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins19p0_valid : bins19p0.all (fun a ↦ a.valid context19) = true := by
  decide +kernel

theorem bins19p1_valid : bins19p1.all (fun a ↦ a.valid context19) = true := by
  decide +kernel

theorem bins19p2_valid : bins19p2.all (fun a ↦ a.valid context19) = true := by
  decide +kernel

theorem bins19p3_valid : bins19p3.all (fun a ↦ a.valid context19) = true := by
  decide +kernel

theorem knot19 : AtKnot heights 19 := by
  refine ⟨context19, bins19, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins19, List.all_append, bins19p0_valid,
    bins19p1_valid,
    bins19p2_valid,
    bins19p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
