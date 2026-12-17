module

public import ProphetSeparation.Calibration.Moments37
public import ProphetSeparation.Calibration.Moments38
public import ProphetSeparation.Calibration.Price38
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 38/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile38_valid : tiles 37 0 slab38 row37 row38 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
