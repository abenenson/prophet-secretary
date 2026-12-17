module

public import ProphetSeparation.Calibration.Moments39
public import ProphetSeparation.Calibration.Moments40
public import ProphetSeparation.Calibration.Price40
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 40/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile40_valid : tiles 39 0 slab40 row39 row40 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
