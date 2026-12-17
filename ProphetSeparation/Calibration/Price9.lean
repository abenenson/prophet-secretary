module

public import ProphetSeparation.Calibration.Slab9

/-!
# Prices for crossing slab ending at 9/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab9b0_valid : slab9b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab9b1_valid : slab9b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab9b2_valid : slab9b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab9b3_valid : slab9b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab9b4_valid : slab9b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab9b5_valid : slab9b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab9_valid : slab9.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab9, List.all_append, slab9b0_valid,
    slab9b1_valid,
    slab9b2_valid,
    slab9b3_valid,
    slab9b4_valid,
    slab9b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
