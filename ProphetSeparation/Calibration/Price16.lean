module

public import ProphetSeparation.Calibration.Slab16

/-!
# Prices for crossing slab ending at 16/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab16b0_valid : slab16b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab16b1_valid : slab16b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab16b2_valid : slab16b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab16b3_valid : slab16b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab16b4_valid : slab16b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab16b5_valid : slab16b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab16_valid : slab16.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab16, List.all_append, slab16b0_valid,
    slab16b1_valid,
    slab16b2_valid,
    slab16b3_valid,
    slab16b4_valid,
    slab16b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
