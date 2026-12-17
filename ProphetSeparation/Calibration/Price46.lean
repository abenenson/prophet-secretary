module

public import ProphetSeparation.Calibration.Slab46

/-!
# Prices for crossing slab ending at 46/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab46b0_valid : slab46b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab46b1_valid : slab46b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab46b2_valid : slab46b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab46b3_valid : slab46b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab46b4_valid : slab46b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab46_valid : slab46.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab46, List.all_append, slab46b0_valid,
    slab46b1_valid,
    slab46b2_valid,
    slab46b3_valid,
    slab46b4_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
