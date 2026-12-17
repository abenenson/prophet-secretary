module

public import ProphetSeparation.Calibration.Moments15
public import ProphetSeparation.Calibration.Moments16
public import ProphetSeparation.Calibration.Price16
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 16/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile16_valid : tiles 15 0 slab16 row15 row16 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
