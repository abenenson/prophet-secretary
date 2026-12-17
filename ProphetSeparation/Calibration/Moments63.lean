module

public import ProphetSeparation.Calibration.Row63

/-!
# Moment enclosures at crossing 63/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row63b0_valid : row63b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row63_valid : row63.all (fun v ↦ v.valid primitives) = true := by
  exact row63b0_valid

end ProphetSeparation.Calibration.Grid
