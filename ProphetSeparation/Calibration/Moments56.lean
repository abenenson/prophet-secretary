module

public import ProphetSeparation.Calibration.Row56

/-!
# Moment enclosures at crossing 56/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row56b0_valid : row56b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row56b1_valid : row56b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row56_valid : row56.all (fun v ↦ v.valid primitives) = true := by
  simp only [row56, List.all_append, row56b0_valid,
    row56b1_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
