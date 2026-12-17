module

public import ProphetSeparation.Calibration.Moments17
public import ProphetSeparation.Calibration.Moments18
public import ProphetSeparation.Calibration.Price18
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 18/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile18_valid : tiles 17 0 slab18 row17 row18 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
