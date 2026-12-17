module

public import ProphetSeparation.Calibration.Moments46
public import ProphetSeparation.Calibration.Moments47
public import ProphetSeparation.Calibration.Price47
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 47/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile47_valid : tiles 46 0 slab47 row46 row47 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
