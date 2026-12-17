module

public import ProphetSeparation.Calibration.Moments34
public import ProphetSeparation.Calibration.Moments35
public import ProphetSeparation.Calibration.Price35
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 35/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile35_valid : tiles 34 0 slab35 row34 row35 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
