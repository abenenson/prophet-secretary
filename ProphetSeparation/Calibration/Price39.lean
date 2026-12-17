module

public import ProphetSeparation.Calibration.Slab39

/-!
# Prices for crossing slab ending at 39/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab39b0_valid : slab39b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab39b1_valid : slab39b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab39b2_valid : slab39b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab39b3_valid : slab39b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab39b4_valid : slab39b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab39b5_valid : slab39b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab39_valid : slab39.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab39, List.all_append, slab39b0_valid,
    slab39b1_valid,
    slab39b2_valid,
    slab39b3_valid,
    slab39b4_valid,
    slab39b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
