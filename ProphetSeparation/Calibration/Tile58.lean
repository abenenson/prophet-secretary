module

public import ProphetSeparation.Calibration.Moments57
public import ProphetSeparation.Calibration.Moments58
public import ProphetSeparation.Calibration.Price58
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 58/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile58_valid : tiles 57 0 slab58 row57 row58 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
