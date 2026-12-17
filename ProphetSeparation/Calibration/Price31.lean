module

public import ProphetSeparation.Calibration.Slab31

/-!
# Prices for crossing slab ending at 31/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab31b0_valid : slab31b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab31b1_valid : slab31b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab31b2_valid : slab31b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab31b3_valid : slab31b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab31b4_valid : slab31b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab31b5_valid : slab31b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab31_valid : slab31.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab31, List.all_append, slab31b0_valid,
    slab31b1_valid,
    slab31b2_valid,
    slab31b3_valid,
    slab31b4_valid,
    slab31b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
