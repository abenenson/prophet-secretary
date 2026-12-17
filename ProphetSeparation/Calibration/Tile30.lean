module

public import ProphetSeparation.Calibration.Moments29
public import ProphetSeparation.Calibration.Moments30
public import ProphetSeparation.Calibration.Price30
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 30/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile30_valid : tiles 29 0 slab30 row29 row30 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
