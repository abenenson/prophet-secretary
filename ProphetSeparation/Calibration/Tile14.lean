module

public import ProphetSeparation.Calibration.Moments13
public import ProphetSeparation.Calibration.Moments14
public import ProphetSeparation.Calibration.Price14
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 14/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile14_valid : tiles 13 0 slab14 row13 row14 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
