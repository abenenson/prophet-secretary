module

public import ProphetSeparation.Calibration.Mass25

/-!
# Certified row at residual knot 25/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins25p0_valid : bins25p0.all (fun a ↦ a.valid context25) = true := by
  decide +kernel

theorem bins25p1_valid : bins25p1.all (fun a ↦ a.valid context25) = true := by
  decide +kernel

theorem bins25p2_valid : bins25p2.all (fun a ↦ a.valid context25) = true := by
  decide +kernel

theorem bins25p3_valid : bins25p3.all (fun a ↦ a.valid context25) = true := by
  decide +kernel

theorem knot25 : AtKnot heights 25 := by
  refine ⟨context25, bins25, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins25, List.all_append, bins25p0_valid,
    bins25p1_valid,
    bins25p2_valid,
    bins25p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
