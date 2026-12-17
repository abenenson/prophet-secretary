module

public import ProphetSeparation.Calibration.Slab11

/-!
# Prices for crossing slab ending at 11/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab11b0_valid : slab11b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab11b1_valid : slab11b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab11b2_valid : slab11b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab11b3_valid : slab11b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab11b4_valid : slab11b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab11b5_valid : slab11b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab11_valid : slab11.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab11, List.all_append, slab11b0_valid,
    slab11b1_valid,
    slab11b2_valid,
    slab11b3_valid,
    slab11b4_valid,
    slab11b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
