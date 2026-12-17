module

public import ProphetSeparation.Calibration.Slab60

/-!
# Prices for crossing slab ending at 60/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab60b0_valid : slab60b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab60b1_valid : slab60b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab60_valid : slab60.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab60, List.all_append, slab60b0_valid,
    slab60b1_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
