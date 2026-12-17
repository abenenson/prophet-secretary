module

public import ProphetSeparation.Calibration.Slab43

/-!
# Prices for crossing slab ending at 43/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab43b0_valid : slab43b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab43b1_valid : slab43b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab43b2_valid : slab43b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab43b3_valid : slab43b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab43b4_valid : slab43b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab43_valid : slab43.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab43, List.all_append, slab43b0_valid,
    slab43b1_valid,
    slab43b2_valid,
    slab43b3_valid,
    slab43b4_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
