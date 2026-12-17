module

public import ProphetSeparation.Calibration.Slab30

/-!
# Prices for crossing slab ending at 30/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab30b0_valid : slab30b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab30b1_valid : slab30b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab30b2_valid : slab30b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab30b3_valid : slab30b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab30b4_valid : slab30b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab30b5_valid : slab30b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab30_valid : slab30.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab30, List.all_append, slab30b0_valid,
    slab30b1_valid,
    slab30b2_valid,
    slab30b3_valid,
    slab30b4_valid,
    slab30b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
