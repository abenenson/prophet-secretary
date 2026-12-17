module

public import ProphetSeparation.Calibration.Moments5
public import ProphetSeparation.Calibration.Moments6
public import ProphetSeparation.Calibration.Price6
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 6/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile6_valid : tiles 5 0 slab6 row5 row6 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
