module

public import ProphetSeparation.Calibration.Moments56
public import ProphetSeparation.Calibration.Moments57
public import ProphetSeparation.Calibration.Price57
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 57/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile57_valid : tiles 56 0 slab57 row56 row57 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
