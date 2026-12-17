module

public import ProphetSeparation.Calibration.Moments12
public import ProphetSeparation.Calibration.Moments13
public import ProphetSeparation.Calibration.Price13
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 13/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile13_valid : tiles 12 0 slab13 row12 row13 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
