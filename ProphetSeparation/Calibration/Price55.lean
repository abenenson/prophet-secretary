module

public import ProphetSeparation.Calibration.Slab55

/-!
# Prices for crossing slab ending at 55/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab55b0_valid : slab55b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab55b1_valid : slab55b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab55b2_valid : slab55b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab55_valid : slab55.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab55, List.all_append, slab55b0_valid,
    slab55b1_valid,
    slab55b2_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
