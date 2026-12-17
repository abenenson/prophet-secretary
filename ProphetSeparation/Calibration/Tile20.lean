module

public import ProphetSeparation.Calibration.Moments19
public import ProphetSeparation.Calibration.Moments20
public import ProphetSeparation.Calibration.Price20
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 20/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile20_valid : tiles 19 0 slab20 row19 row20 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
