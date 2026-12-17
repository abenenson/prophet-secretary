module

public import ProphetSeparation.Calibration.Slab14

/-!
# Prices for crossing slab ending at 14/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab14b0_valid : slab14b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab14b1_valid : slab14b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab14b2_valid : slab14b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab14b3_valid : slab14b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab14b4_valid : slab14b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab14b5_valid : slab14b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab14_valid : slab14.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab14, List.all_append, slab14b0_valid,
    slab14b1_valid,
    slab14b2_valid,
    slab14b3_valid,
    slab14b4_valid,
    slab14b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
