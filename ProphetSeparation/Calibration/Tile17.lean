module

public import ProphetSeparation.Calibration.Moments16
public import ProphetSeparation.Calibration.Moments17
public import ProphetSeparation.Calibration.Price17
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 17/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile17_valid : tiles 16 0 slab17 row16 row17 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
