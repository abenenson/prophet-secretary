module

public import ProphetSeparation.Calibration.Slab3

/-!
# Prices for crossing slab ending at 3/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab3b0_valid : slab3b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab3b1_valid : slab3b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab3b2_valid : slab3b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab3b3_valid : slab3b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab3b4_valid : slab3b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab3b5_valid : slab3b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab3_valid : slab3.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab3, List.all_append, slab3b0_valid,
    slab3b1_valid,
    slab3b2_valid,
    slab3b3_valid,
    slab3b4_valid,
    slab3b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
