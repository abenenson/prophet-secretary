module

public import ProphetSeparation.Calibration.Moments51
public import ProphetSeparation.Calibration.Moments52
public import ProphetSeparation.Calibration.Price52
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 52/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile52_valid : tiles 51 0 slab52 row51 row52 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
