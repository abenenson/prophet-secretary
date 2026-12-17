module

public import ProphetSeparation.Calibration.Slab5

/-!
# Prices for crossing slab ending at 5/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab5b0_valid : slab5b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab5b1_valid : slab5b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab5b2_valid : slab5b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab5b3_valid : slab5b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab5b4_valid : slab5b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab5b5_valid : slab5b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab5_valid : slab5.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab5, List.all_append, slab5b0_valid,
    slab5b1_valid,
    slab5b2_valid,
    slab5b3_valid,
    slab5b4_valid,
    slab5b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
