module

public import ProphetSeparation.Calibration.Moments44
public import ProphetSeparation.Calibration.Moments45
public import ProphetSeparation.Calibration.Price45
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 45/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile45_valid : tiles 44 0 slab45 row44 row45 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
