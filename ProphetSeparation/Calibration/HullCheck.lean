module

public import ProphetSeparation.Calibration.HullTest

/-!
# Checking the 128 polygon bills and short-crossing charges
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem columns_size : columns.length = 128 := by decide +kernel

theorem hulls_checked : every hullTest 128 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
