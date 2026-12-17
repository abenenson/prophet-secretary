module

public import ProphetSeparation.Calibration.Moments2
public import ProphetSeparation.Calibration.Moments3
public import ProphetSeparation.Calibration.Price3
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 3/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile3_valid : tiles 2 0 slab3 row2 row3 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
