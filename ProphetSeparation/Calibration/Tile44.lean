module

public import ProphetSeparation.Calibration.Moments43
public import ProphetSeparation.Calibration.Moments44
public import ProphetSeparation.Calibration.Price44
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 44/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile44_valid : tiles 43 0 slab44 row43 row44 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
