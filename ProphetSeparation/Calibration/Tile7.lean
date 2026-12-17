module

public import ProphetSeparation.Calibration.Moments6
public import ProphetSeparation.Calibration.Moments7
public import ProphetSeparation.Calibration.Price7
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 7/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile7_valid : tiles 6 0 slab7 row6 row7 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
