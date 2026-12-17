module

public import ProphetSeparation.Calibration.Moments23
public import ProphetSeparation.Calibration.Moments24
public import ProphetSeparation.Calibration.Price24
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 24/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile24_valid : tiles 23 0 slab24 row23 row24 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
