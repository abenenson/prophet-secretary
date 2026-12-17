module

public import ProphetSeparation.Calibration.Slab41

/-!
# Prices for crossing slab ending at 41/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab41b0_valid : slab41b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab41b1_valid : slab41b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab41b2_valid : slab41b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab41b3_valid : slab41b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab41b4_valid : slab41b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab41b5_valid : slab41b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab41_valid : slab41.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab41, List.all_append, slab41b0_valid,
    slab41b1_valid,
    slab41b2_valid,
    slab41b3_valid,
    slab41b4_valid,
    slab41b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
