module

public import ProphetSeparation.Calibration.Row61

/-!
# Moment enclosures at crossing 61/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row61b0_valid : row61b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row61_valid : row61.all (fun v ↦ v.valid primitives) = true := by
  exact row61b0_valid

end ProphetSeparation.Calibration.Grid
