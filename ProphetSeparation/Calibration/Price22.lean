module

public import ProphetSeparation.Calibration.Slab22

/-!
# Prices for crossing slab ending at 22/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab22b0_valid : slab22b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab22b1_valid : slab22b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab22b2_valid : slab22b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab22b3_valid : slab22b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab22b4_valid : slab22b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab22b5_valid : slab22b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab22_valid : slab22.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab22, List.all_append, slab22b0_valid,
    slab22b1_valid,
    slab22b2_valid,
    slab22b3_valid,
    slab22b4_valid,
    slab22b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
