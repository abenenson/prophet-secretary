module

public import ProphetSeparation.Calibration.Moments14
public import ProphetSeparation.Calibration.Moments15
public import ProphetSeparation.Calibration.Price15
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 15/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile15_valid : tiles 14 0 slab15 row14 row15 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
