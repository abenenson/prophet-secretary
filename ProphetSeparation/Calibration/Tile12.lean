module

public import ProphetSeparation.Calibration.Moments11
public import ProphetSeparation.Calibration.Moments12
public import ProphetSeparation.Calibration.Price12
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 12/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile12_valid : tiles 11 0 slab12 row11 row12 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
