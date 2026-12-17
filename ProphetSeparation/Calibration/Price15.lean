module

public import ProphetSeparation.Calibration.Slab15

/-!
# Prices for crossing slab ending at 15/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab15b0_valid : slab15b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab15b1_valid : slab15b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab15b2_valid : slab15b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab15b3_valid : slab15b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab15b4_valid : slab15b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab15b5_valid : slab15b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab15_valid : slab15.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab15, List.all_append, slab15b0_valid,
    slab15b1_valid,
    slab15b2_valid,
    slab15b3_valid,
    slab15b4_valid,
    slab15b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
