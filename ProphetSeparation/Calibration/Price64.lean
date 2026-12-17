module

public import ProphetSeparation.Calibration.Slab64

/-!
# Prices for crossing slab ending at 64/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab64b0_valid : slab64b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab64_valid : slab64.all (fun a ↦ a.all 0 columns) = true := by
  exact slab64b0_valid

end ProphetSeparation.Calibration.Grid
