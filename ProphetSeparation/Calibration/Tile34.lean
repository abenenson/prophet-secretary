module

public import ProphetSeparation.Calibration.Moments33
public import ProphetSeparation.Calibration.Moments34
public import ProphetSeparation.Calibration.Price34
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 34/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile34_valid : tiles 33 0 slab34 row33 row34 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
