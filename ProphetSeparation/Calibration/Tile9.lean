module

public import ProphetSeparation.Calibration.Moments8
public import ProphetSeparation.Calibration.Moments9
public import ProphetSeparation.Calibration.Price9
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 9/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile9_valid : tiles 8 0 slab9 row8 row9 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
