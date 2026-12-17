module

public import ProphetSeparation.Calibration.Moments10
public import ProphetSeparation.Calibration.Moments11
public import ProphetSeparation.Calibration.Price11
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 11/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile11_valid : tiles 10 0 slab11 row10 row11 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
