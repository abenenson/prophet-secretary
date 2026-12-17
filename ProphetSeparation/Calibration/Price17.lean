module

public import ProphetSeparation.Calibration.Slab17

/-!
# Prices for crossing slab ending at 17/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab17b0_valid : slab17b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab17b1_valid : slab17b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab17b2_valid : slab17b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab17b3_valid : slab17b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab17b4_valid : slab17b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab17b5_valid : slab17b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab17_valid : slab17.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab17, List.all_append, slab17b0_valid,
    slab17b1_valid,
    slab17b2_valid,
    slab17b3_valid,
    slab17b4_valid,
    slab17b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
