module

public import ProphetSeparation.Calibration.Moments35
public import ProphetSeparation.Calibration.Moments36
public import ProphetSeparation.Calibration.Price36
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 36/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile36_valid : tiles 35 0 slab36 row35 row36 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
