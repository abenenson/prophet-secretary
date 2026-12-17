module

public import ProphetSeparation.Calibration.Moments52
public import ProphetSeparation.Calibration.Moments53
public import ProphetSeparation.Calibration.Price53
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 53/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile53_valid : tiles 52 0 slab53 row52 row53 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
