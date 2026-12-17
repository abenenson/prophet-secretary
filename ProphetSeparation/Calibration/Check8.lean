module

public import ProphetSeparation.Calibration.Mass8

/-!
# Certified row at residual knot 8/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins8p0_valid : bins8p0.all (fun a ↦ a.valid context8) = true := by
  decide +kernel

theorem bins8p1_valid : bins8p1.all (fun a ↦ a.valid context8) = true := by
  decide +kernel

theorem bins8p2_valid : bins8p2.all (fun a ↦ a.valid context8) = true := by
  decide +kernel

theorem bins8p3_valid : bins8p3.all (fun a ↦ a.valid context8) = true := by
  decide +kernel

theorem knot8 : AtKnot heights 8 := by
  refine ⟨context8, bins8, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins8, List.all_append, bins8p0_valid,
    bins8p1_valid,
    bins8p2_valid,
    bins8p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
