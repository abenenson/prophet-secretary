module

public import ProphetSeparation.Calibration.Slab10

/-!
# Prices for crossing slab ending at 10/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab10b0_valid : slab10b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab10b1_valid : slab10b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab10b2_valid : slab10b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab10b3_valid : slab10b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab10b4_valid : slab10b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab10b5_valid : slab10b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab10_valid : slab10.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab10, List.all_append, slab10b0_valid,
    slab10b1_valid,
    slab10b2_valid,
    slab10b3_valid,
    slab10b4_valid,
    slab10b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
