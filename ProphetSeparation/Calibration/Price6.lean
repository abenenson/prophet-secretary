module

public import ProphetSeparation.Calibration.Slab6

/-!
# Prices for crossing slab ending at 6/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab6b0_valid : slab6b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab6b1_valid : slab6b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab6b2_valid : slab6b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab6b3_valid : slab6b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab6b4_valid : slab6b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab6b5_valid : slab6b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab6_valid : slab6.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab6, List.all_append, slab6b0_valid,
    slab6b1_valid,
    slab6b2_valid,
    slab6b3_valid,
    slab6b4_valid,
    slab6b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
