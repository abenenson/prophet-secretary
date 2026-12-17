module

public import ProphetSeparation.Calibration.Moments38
public import ProphetSeparation.Calibration.Moments39
public import ProphetSeparation.Calibration.Price39
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 39/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile39_valid : tiles 38 0 slab39 row38 row39 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
