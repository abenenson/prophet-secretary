module

public import ProphetSeparation.Calibration.Slab32

/-!
# Prices for crossing slab ending at 32/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab32b0_valid : slab32b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab32b1_valid : slab32b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab32b2_valid : slab32b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab32b3_valid : slab32b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab32b4_valid : slab32b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab32b5_valid : slab32b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab32_valid : slab32.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab32, List.all_append, slab32b0_valid,
    slab32b1_valid,
    slab32b2_valid,
    slab32b3_valid,
    slab32b4_valid,
    slab32b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
