module

public import ProphetSeparation.Calibration.Mass2

/-!
# Certified row at residual knot 2/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins2p0_valid : bins2p0.all (fun a ↦ a.valid context2) = true := by
  decide +kernel

theorem bins2p1_valid : bins2p1.all (fun a ↦ a.valid context2) = true := by
  decide +kernel

theorem bins2p2_valid : bins2p2.all (fun a ↦ a.valid context2) = true := by
  decide +kernel

theorem bins2p3_valid : bins2p3.all (fun a ↦ a.valid context2) = true := by
  decide +kernel

theorem knot2 : AtKnot heights 2 := by
  refine ⟨context2, bins2, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins2, List.all_append, bins2p0_valid,
    bins2p1_valid,
    bins2p2_valid,
    bins2p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
