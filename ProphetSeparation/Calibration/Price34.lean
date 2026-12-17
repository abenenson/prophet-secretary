module

public import ProphetSeparation.Calibration.Slab34

/-!
# Prices for crossing slab ending at 34/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab34b0_valid : slab34b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab34b1_valid : slab34b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab34b2_valid : slab34b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab34b3_valid : slab34b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab34b4_valid : slab34b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab34b5_valid : slab34b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab34_valid : slab34.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab34, List.all_append, slab34b0_valid,
    slab34b1_valid,
    slab34b2_valid,
    slab34b3_valid,
    slab34b4_valid,
    slab34b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
