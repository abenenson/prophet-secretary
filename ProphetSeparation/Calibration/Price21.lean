module

public import ProphetSeparation.Calibration.Slab21

/-!
# Prices for crossing slab ending at 21/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab21b0_valid : slab21b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab21b1_valid : slab21b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab21b2_valid : slab21b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab21b3_valid : slab21b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab21b4_valid : slab21b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab21b5_valid : slab21b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab21_valid : slab21.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab21, List.all_append, slab21b0_valid,
    slab21b1_valid,
    slab21b2_valid,
    slab21b3_valid,
    slab21b4_valid,
    slab21b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
