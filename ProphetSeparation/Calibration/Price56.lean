module

public import ProphetSeparation.Calibration.Slab56

/-!
# Prices for crossing slab ending at 56/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab56b0_valid : slab56b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab56b1_valid : slab56b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab56_valid : slab56.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab56, List.all_append, slab56b0_valid,
    slab56b1_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
