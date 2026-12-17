module

public import ProphetSeparation.Calibration.Slab57

/-!
# Prices for crossing slab ending at 57/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab57b0_valid : slab57b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab57b1_valid : slab57b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab57_valid : slab57.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab57, List.all_append, slab57b0_valid,
    slab57b1_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
