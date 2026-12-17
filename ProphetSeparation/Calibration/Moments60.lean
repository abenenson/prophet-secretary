module

public import ProphetSeparation.Calibration.Row60

/-!
# Moment enclosures at crossing 60/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row60b0_valid : row60b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row60b1_valid : row60b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row60_valid : row60.all (fun v ↦ v.valid primitives) = true := by
  simp only [row60, List.all_append, row60b0_valid,
    row60b1_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
