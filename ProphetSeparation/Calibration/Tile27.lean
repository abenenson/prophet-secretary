module

public import ProphetSeparation.Calibration.Moments26
public import ProphetSeparation.Calibration.Moments27
public import ProphetSeparation.Calibration.Price27
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 27/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile27_valid : tiles 26 0 slab27 row26 row27 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
