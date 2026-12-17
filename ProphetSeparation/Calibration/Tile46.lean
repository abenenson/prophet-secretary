module

public import ProphetSeparation.Calibration.Moments45
public import ProphetSeparation.Calibration.Moments46
public import ProphetSeparation.Calibration.Price46
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 46/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile46_valid : tiles 45 0 slab46 row45 row46 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
