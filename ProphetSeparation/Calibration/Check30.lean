module

public import ProphetSeparation.Calibration.Mass30

/-!
# Certified row at residual knot 30/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins30p0_valid : bins30p0.all (fun a ↦ a.valid context30) = true := by
  decide +kernel

theorem bins30p1_valid : bins30p1.all (fun a ↦ a.valid context30) = true := by
  decide +kernel

theorem bins30p2_valid : bins30p2.all (fun a ↦ a.valid context30) = true := by
  decide +kernel

theorem bins30p3_valid : bins30p3.all (fun a ↦ a.valid context30) = true := by
  decide +kernel

theorem knot30 : AtKnot heights 30 := by
  refine ⟨context30, bins30, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins30, List.all_append, bins30p0_valid,
    bins30p1_valid,
    bins30p2_valid,
    bins30p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
