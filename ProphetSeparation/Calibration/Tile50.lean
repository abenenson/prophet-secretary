module

public import ProphetSeparation.Calibration.Moments49
public import ProphetSeparation.Calibration.Moments50
public import ProphetSeparation.Calibration.Price50
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 50/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile50_valid : tiles 49 0 slab50 row49 row50 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
