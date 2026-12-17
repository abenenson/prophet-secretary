module

public import ProphetSeparation.Calibration.Moments53
public import ProphetSeparation.Calibration.Moments54
public import ProphetSeparation.Calibration.Price54
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 54/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile54_valid : tiles 53 0 slab54 row53 row54 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
