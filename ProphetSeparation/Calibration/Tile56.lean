module

public import ProphetSeparation.Calibration.Moments55
public import ProphetSeparation.Calibration.Moments56
public import ProphetSeparation.Calibration.Price56
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 56/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile56_valid : tiles 55 0 slab56 row55 row56 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
