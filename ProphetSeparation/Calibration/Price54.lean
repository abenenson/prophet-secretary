module

public import ProphetSeparation.Calibration.Slab54

/-!
# Prices for crossing slab ending at 54/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab54b0_valid : slab54b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab54b1_valid : slab54b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab54b2_valid : slab54b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab54_valid : slab54.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab54, List.all_append, slab54b0_valid,
    slab54b1_valid,
    slab54b2_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
