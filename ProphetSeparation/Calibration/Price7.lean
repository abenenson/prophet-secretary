module

public import ProphetSeparation.Calibration.Slab7

/-!
# Prices for crossing slab ending at 7/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab7b0_valid : slab7b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab7b1_valid : slab7b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab7b2_valid : slab7b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab7b3_valid : slab7b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab7b4_valid : slab7b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab7b5_valid : slab7b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab7_valid : slab7.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab7, List.all_append, slab7b0_valid,
    slab7b1_valid,
    slab7b2_valid,
    slab7b3_valid,
    slab7b4_valid,
    slab7b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
