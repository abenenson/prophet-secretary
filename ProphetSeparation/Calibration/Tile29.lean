module

public import ProphetSeparation.Calibration.Moments28
public import ProphetSeparation.Calibration.Moments29
public import ProphetSeparation.Calibration.Price29
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 29/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile29_valid : tiles 28 0 slab29 row28 row29 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
