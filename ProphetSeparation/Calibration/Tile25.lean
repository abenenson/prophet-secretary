module

public import ProphetSeparation.Calibration.Moments24
public import ProphetSeparation.Calibration.Moments25
public import ProphetSeparation.Calibration.Price25
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 25/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile25_valid : tiles 24 0 slab25 row24 row25 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
