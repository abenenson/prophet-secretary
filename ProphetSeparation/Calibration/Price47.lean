module

public import ProphetSeparation.Calibration.Slab47

/-!
# Prices for crossing slab ending at 47/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab47b0_valid : slab47b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab47b1_valid : slab47b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab47b2_valid : slab47b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab47b3_valid : slab47b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab47_valid : slab47.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab47, List.all_append, slab47b0_valid,
    slab47b1_valid,
    slab47b2_valid,
    slab47b3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
