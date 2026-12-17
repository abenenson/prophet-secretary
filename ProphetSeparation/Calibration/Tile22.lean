module

public import ProphetSeparation.Calibration.Moments21
public import ProphetSeparation.Calibration.Moments22
public import ProphetSeparation.Calibration.Price22
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 22/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile22_valid : tiles 21 0 slab22 row21 row22 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
