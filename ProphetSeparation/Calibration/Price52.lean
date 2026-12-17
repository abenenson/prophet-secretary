module

public import ProphetSeparation.Calibration.Slab52

/-!
# Prices for crossing slab ending at 52/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab52b0_valid : slab52b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab52b1_valid : slab52b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab52b2_valid : slab52b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab52_valid : slab52.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab52, List.all_append, slab52b0_valid,
    slab52b1_valid,
    slab52b2_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
