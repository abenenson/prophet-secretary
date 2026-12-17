module

public import ProphetSeparation.Calibration.Slab58

/-!
# Prices for crossing slab ending at 58/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab58b0_valid : slab58b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab58b1_valid : slab58b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab58_valid : slab58.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab58, List.all_append, slab58b0_valid,
    slab58b1_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
