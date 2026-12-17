module

public import ProphetSeparation.Calibration.Slab45

/-!
# Prices for crossing slab ending at 45/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab45b0_valid : slab45b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab45b1_valid : slab45b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab45b2_valid : slab45b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab45b3_valid : slab45b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab45b4_valid : slab45b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab45_valid : slab45.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab45, List.all_append, slab45b0_valid,
    slab45b1_valid,
    slab45b2_valid,
    slab45b3_valid,
    slab45b4_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
