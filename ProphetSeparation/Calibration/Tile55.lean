module

public import ProphetSeparation.Calibration.Moments54
public import ProphetSeparation.Calibration.Moments55
public import ProphetSeparation.Calibration.Price55
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 55/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile55_valid : tiles 54 0 slab55 row54 row55 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
