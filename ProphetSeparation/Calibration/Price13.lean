module

public import ProphetSeparation.Calibration.Slab13

/-!
# Prices for crossing slab ending at 13/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab13b0_valid : slab13b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab13b1_valid : slab13b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab13b2_valid : slab13b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab13b3_valid : slab13b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab13b4_valid : slab13b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab13b5_valid : slab13b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab13_valid : slab13.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab13, List.all_append, slab13b0_valid,
    slab13b1_valid,
    slab13b2_valid,
    slab13b3_valid,
    slab13b4_valid,
    slab13b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
