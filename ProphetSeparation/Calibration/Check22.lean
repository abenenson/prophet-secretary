module

public import ProphetSeparation.Calibration.Mass22

/-!
# Certified row at residual knot 22/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins22p0_valid : bins22p0.all (fun a ↦ a.valid context22) = true := by
  decide +kernel

theorem bins22p1_valid : bins22p1.all (fun a ↦ a.valid context22) = true := by
  decide +kernel

theorem bins22p2_valid : bins22p2.all (fun a ↦ a.valid context22) = true := by
  decide +kernel

theorem bins22p3_valid : bins22p3.all (fun a ↦ a.valid context22) = true := by
  decide +kernel

theorem knot22 : AtKnot heights 22 := by
  refine ⟨context22, bins22, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins22, List.all_append, bins22p0_valid,
    bins22p1_valid,
    bins22p2_valid,
    bins22p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
