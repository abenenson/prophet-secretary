module

public import ProphetSeparation.Calibration.Slab51

/-!
# Prices for crossing slab ending at 51/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab51b0_valid : slab51b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab51b1_valid : slab51b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab51b2_valid : slab51b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab51_valid : slab51.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab51, List.all_append, slab51b0_valid,
    slab51b1_valid,
    slab51b2_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
