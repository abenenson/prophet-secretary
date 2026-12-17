module

public import ProphetSeparation.Calibration.Slab18

/-!
# Prices for crossing slab ending at 18/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab18b0_valid : slab18b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab18b1_valid : slab18b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab18b2_valid : slab18b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab18b3_valid : slab18b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab18b4_valid : slab18b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab18b5_valid : slab18b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab18_valid : slab18.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab18, List.all_append, slab18b0_valid,
    slab18b1_valid,
    slab18b2_valid,
    slab18b3_valid,
    slab18b4_valid,
    slab18b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
