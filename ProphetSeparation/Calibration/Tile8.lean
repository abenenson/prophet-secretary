module

public import ProphetSeparation.Calibration.Moments7
public import ProphetSeparation.Calibration.Moments8
public import ProphetSeparation.Calibration.Price8
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 8/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile8_valid : tiles 7 0 slab8 row7 row8 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
