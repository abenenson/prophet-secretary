module

public import ProphetSeparation.Calibration.Slab24

/-!
# Prices for crossing slab ending at 24/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab24b0_valid : slab24b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab24b1_valid : slab24b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab24b2_valid : slab24b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab24b3_valid : slab24b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab24b4_valid : slab24b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab24b5_valid : slab24b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab24_valid : slab24.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab24, List.all_append, slab24b0_valid,
    slab24b1_valid,
    slab24b2_valid,
    slab24b3_valid,
    slab24b4_valid,
    slab24b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
