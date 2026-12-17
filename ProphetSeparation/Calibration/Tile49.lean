module

public import ProphetSeparation.Calibration.Moments48
public import ProphetSeparation.Calibration.Moments49
public import ProphetSeparation.Calibration.Price49
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 49/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile49_valid : tiles 48 0 slab49 row48 row49 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
