module

public import ProphetSeparation.Calibration.Slab36

/-!
# Prices for crossing slab ending at 36/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab36b0_valid : slab36b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab36b1_valid : slab36b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab36b2_valid : slab36b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab36b3_valid : slab36b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab36b4_valid : slab36b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab36b5_valid : slab36b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab36_valid : slab36.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab36, List.all_append, slab36b0_valid,
    slab36b1_valid,
    slab36b2_valid,
    slab36b3_valid,
    slab36b4_valid,
    slab36b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
