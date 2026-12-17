module

public import ProphetSeparation.Calibration.Moments41
public import ProphetSeparation.Calibration.Moments42
public import ProphetSeparation.Calibration.Price42
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 42/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile42_valid : tiles 41 0 slab42 row41 row42 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
