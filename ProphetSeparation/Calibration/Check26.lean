module

public import ProphetSeparation.Calibration.Mass26

/-!
# Certified row at residual knot 26/32
-/

public section

namespace ProphetSeparation.Calibration.Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem bins26p0_valid : bins26p0.all (fun a ↦ a.valid context26) = true := by
  decide +kernel

theorem bins26p1_valid : bins26p1.all (fun a ↦ a.valid context26) = true := by
  decide +kernel

theorem bins26p2_valid : bins26p2.all (fun a ↦ a.valid context26) = true := by
  decide +kernel

theorem bins26p3_valid : bins26p3.all (fun a ↦ a.valid context26) = true := by
  decide +kernel

theorem knot26 : AtKnot heights 26 := by
  refine ⟨context26, bins26, rfl, ?_, ?_⟩
  · decide +kernel
  · simp only [bins26, List.all_append, bins26p0_valid,
    bins26p1_valid,
    bins26p2_valid,
    bins26p3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Mass
