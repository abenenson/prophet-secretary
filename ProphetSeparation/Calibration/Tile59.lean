module

public import ProphetSeparation.Calibration.Moments58
public import ProphetSeparation.Calibration.Moments59
public import ProphetSeparation.Calibration.Price59
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 59/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile59_valid : tiles 58 0 slab59 row58 row59 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
