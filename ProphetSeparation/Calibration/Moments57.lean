module

public import ProphetSeparation.Calibration.Row57

/-!
# Moment enclosures at crossing 57/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row57b0_valid : row57b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row57b1_valid : row57b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row57_valid : row57.all (fun v ↦ v.valid primitives) = true := by
  simp only [row57, List.all_append, row57b0_valid,
    row57b1_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
