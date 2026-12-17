module

public import ProphetSeparation.Calibration.Slab38

/-!
# Prices for crossing slab ending at 38/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab38b0_valid : slab38b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab38b1_valid : slab38b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab38b2_valid : slab38b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab38b3_valid : slab38b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab38b4_valid : slab38b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab38b5_valid : slab38b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab38_valid : slab38.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab38, List.all_append, slab38b0_valid,
    slab38b1_valid,
    slab38b2_valid,
    slab38b3_valid,
    slab38b4_valid,
    slab38b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
