module

public import ProphetSeparation.Calibration.Moments27
public import ProphetSeparation.Calibration.Moments28
public import ProphetSeparation.Calibration.Price28
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 28/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile28_valid : tiles 27 0 slab28 row27 row28 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
