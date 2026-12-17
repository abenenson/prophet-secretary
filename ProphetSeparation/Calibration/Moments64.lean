module

public import ProphetSeparation.Calibration.Row64

/-!
# Moment enclosures at crossing 64/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row64b0_valid : row64b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row64_valid : row64.all (fun v ↦ v.valid primitives) = true := by
  exact row64b0_valid

end ProphetSeparation.Calibration.Grid
