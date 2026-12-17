module

public import ProphetSeparation.Calibration.Moments30
public import ProphetSeparation.Calibration.Moments31
public import ProphetSeparation.Calibration.Price31
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 31/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile31_valid : tiles 30 0 slab31 row30 row31 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
