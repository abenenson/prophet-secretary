module

public import ProphetSeparation.Calibration.Slab27

/-!
# Prices for crossing slab ending at 27/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab27b0_valid : slab27b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab27b1_valid : slab27b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab27b2_valid : slab27b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab27b3_valid : slab27b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab27b4_valid : slab27b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab27b5_valid : slab27b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab27_valid : slab27.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab27, List.all_append, slab27b0_valid,
    slab27b1_valid,
    slab27b2_valid,
    slab27b3_valid,
    slab27b4_valid,
    slab27b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
