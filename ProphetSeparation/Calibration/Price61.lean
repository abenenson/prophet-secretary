module

public import ProphetSeparation.Calibration.Slab61

/-!
# Prices for crossing slab ending at 61/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab61b0_valid : slab61b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab61_valid : slab61.all (fun a ↦ a.all 0 columns) = true := by
  exact slab61b0_valid

end ProphetSeparation.Calibration.Grid
