module

public import ProphetSeparation.Calibration.Moments22
public import ProphetSeparation.Calibration.Moments23
public import ProphetSeparation.Calibration.Price23
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 23/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile23_valid : tiles 22 0 slab23 row22 row23 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
