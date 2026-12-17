module

public import ProphetSeparation.Calibration.Slab59

/-!
# Prices for crossing slab ending at 59/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab59b0_valid : slab59b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab59b1_valid : slab59b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab59_valid : slab59.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab59, List.all_append, slab59b0_valid,
    slab59b1_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
