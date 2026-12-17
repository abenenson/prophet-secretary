module

public import ProphetSeparation.Calibration.Row62

/-!
# Moment enclosures at crossing 62/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row62b0_valid : row62b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row62_valid : row62.all (fun v ↦ v.valid primitives) = true := by
  exact row62b0_valid

end ProphetSeparation.Calibration.Grid
