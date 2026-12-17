module

public import ProphetSeparation.Calibration.Moments9
public import ProphetSeparation.Calibration.Moments10
public import ProphetSeparation.Calibration.Price10
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 10/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile10_valid : tiles 9 0 slab10 row9 row10 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
