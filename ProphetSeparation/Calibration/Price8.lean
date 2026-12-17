module

public import ProphetSeparation.Calibration.Slab8

/-!
# Prices for crossing slab ending at 8/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab8b0_valid : slab8b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab8b1_valid : slab8b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab8b2_valid : slab8b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab8b3_valid : slab8b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab8b4_valid : slab8b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab8b5_valid : slab8b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab8_valid : slab8.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab8, List.all_append, slab8b0_valid,
    slab8b1_valid,
    slab8b2_valid,
    slab8b3_valid,
    slab8b4_valid,
    slab8b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
