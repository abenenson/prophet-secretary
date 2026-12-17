module

public import ProphetSeparation.Calibration.Moments60
public import ProphetSeparation.Calibration.Moments61
public import ProphetSeparation.Calibration.Price61
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 61/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile61_valid : tiles 60 0 slab61 row60 row61 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
