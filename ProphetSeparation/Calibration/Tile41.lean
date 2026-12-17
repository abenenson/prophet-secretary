module

public import ProphetSeparation.Calibration.Moments40
public import ProphetSeparation.Calibration.Moments41
public import ProphetSeparation.Calibration.Price41
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 41/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile41_valid : tiles 40 0 slab41 row40 row41 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
