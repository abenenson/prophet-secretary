module

public import ProphetSeparation.Calibration.Moments3
public import ProphetSeparation.Calibration.Moments4
public import ProphetSeparation.Calibration.Price4
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 4/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile4_valid : tiles 3 0 slab4 row3 row4 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
