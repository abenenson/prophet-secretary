module

public import ProphetSeparation.Calibration.Slab23

/-!
# Prices for crossing slab ending at 23/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab23b0_valid : slab23b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab23b1_valid : slab23b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab23b2_valid : slab23b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab23b3_valid : slab23b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab23b4_valid : slab23b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab23b5_valid : slab23b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab23_valid : slab23.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab23, List.all_append, slab23b0_valid,
    slab23b1_valid,
    slab23b2_valid,
    slab23b3_valid,
    slab23b4_valid,
    slab23b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
