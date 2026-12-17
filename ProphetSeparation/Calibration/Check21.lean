module

public import ProphetSeparation.Calibration.Mass21

/-!
# Certified row at residual knot 21/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins21p0_valid : bins21p0.all (fun a ↦ a.valid context21) = true := by
  decide +kernel

theorem bins21p1_valid : bins21p1.all (fun a ↦ a.valid context21) = true := by
  decide +kernel

theorem bins21p2_valid : bins21p2.all (fun a ↦ a.valid context21) = true := by
  decide +kernel

theorem bins21p3_valid : bins21p3.all (fun a ↦ a.valid context21) = true := by
  decide +kernel

theorem knot21 : AtKnot heights 21 := by
  refine ⟨context21, bins21, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins21, List.all_append, bins21p0_valid,
    bins21p1_valid,
    bins21p2_valid,
    bins21p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
