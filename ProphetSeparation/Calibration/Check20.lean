module

public import ProphetSeparation.Calibration.Mass20

/-!
# Certified row at residual knot 20/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins20p0_valid : bins20p0.all (fun a ↦ a.valid context20) = true := by
  decide +kernel

theorem bins20p1_valid : bins20p1.all (fun a ↦ a.valid context20) = true := by
  decide +kernel

theorem bins20p2_valid : bins20p2.all (fun a ↦ a.valid context20) = true := by
  decide +kernel

theorem bins20p3_valid : bins20p3.all (fun a ↦ a.valid context20) = true := by
  decide +kernel

theorem knot20 : AtKnot heights 20 := by
  refine ⟨context20, bins20, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins20, List.all_append, bins20p0_valid,
    bins20p1_valid,
    bins20p2_valid,
    bins20p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
