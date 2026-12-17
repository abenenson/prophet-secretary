module

public import ProphetSeparation.Calibration.Moments62
public import ProphetSeparation.Calibration.Moments63
public import ProphetSeparation.Calibration.Price63
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 63/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile63_valid : tiles 62 0 slab63 row62 row63 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
