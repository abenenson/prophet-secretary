module

public import ProphetSeparation.Calibration.Moments4
public import ProphetSeparation.Calibration.Moments5
public import ProphetSeparation.Calibration.Price5
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 5/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile5_valid : tiles 4 0 slab5 row4 row5 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
