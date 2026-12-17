module

public import ProphetSeparation.Calibration.Slab50

/-!
# Prices for crossing slab ending at 50/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab50b0_valid : slab50b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab50b1_valid : slab50b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab50b2_valid : slab50b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab50b3_valid : slab50b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab50_valid : slab50.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab50, List.all_append, slab50b0_valid,
    slab50b1_valid,
    slab50b2_valid,
    slab50b3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
