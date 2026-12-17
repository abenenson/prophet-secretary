module

public import ProphetSeparation.Calibration.Moments63
public import ProphetSeparation.Calibration.Moments64
public import ProphetSeparation.Calibration.Price64
public import ProphetSeparation.Calibration.TileTest

/-!
# Calibration checks through crossing 64/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem tile64_valid : tiles 63 0 slab64 row63 row64 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
