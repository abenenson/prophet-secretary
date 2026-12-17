module

public import ProphetSeparation.Calibration.Slab26

/-!
# Prices for crossing slab ending at 26/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab26b0_valid : slab26b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab26b1_valid : slab26b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab26b2_valid : slab26b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab26b3_valid : slab26b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab26b4_valid : slab26b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab26b5_valid : slab26b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab26_valid : slab26.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab26, List.all_append, slab26b0_valid,
    slab26b1_valid,
    slab26b2_valid,
    slab26b3_valid,
    slab26b4_valid,
    slab26b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
