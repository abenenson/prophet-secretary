module

public import ProphetSeparation.Calibration.Slab25

/-!
# Prices for crossing slab ending at 25/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab25b0_valid : slab25b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab25b1_valid : slab25b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab25b2_valid : slab25b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab25b3_valid : slab25b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab25b4_valid : slab25b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab25b5_valid : slab25b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab25_valid : slab25.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab25, List.all_append, slab25b0_valid,
    slab25b1_valid,
    slab25b2_valid,
    slab25b3_valid,
    slab25b4_valid,
    slab25b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
