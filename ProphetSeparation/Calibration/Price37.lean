module

public import ProphetSeparation.Calibration.Slab37

/-!
# Prices for crossing slab ending at 37/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab37b0_valid : slab37b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab37b1_valid : slab37b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab37b2_valid : slab37b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab37b3_valid : slab37b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab37b4_valid : slab37b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab37b5_valid : slab37b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab37_valid : slab37.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab37, List.all_append, slab37b0_valid,
    slab37b1_valid,
    slab37b2_valid,
    slab37b3_valid,
    slab37b4_valid,
    slab37b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
