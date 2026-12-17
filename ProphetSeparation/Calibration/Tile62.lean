module

public import ProphetSeparation.Calibration.Moments61
public import ProphetSeparation.Calibration.Moments62
public import ProphetSeparation.Calibration.Price62
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 62/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile62_valid : tiles 61 0 slab62 row61 row62 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
