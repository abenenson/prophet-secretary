module

public import ProphetSeparation.Calibration.Moments50
public import ProphetSeparation.Calibration.Moments51
public import ProphetSeparation.Calibration.Price51
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 51/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile51_valid : tiles 50 0 slab51 row50 row51 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
