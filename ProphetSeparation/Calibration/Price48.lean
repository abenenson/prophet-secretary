module

public import ProphetSeparation.Calibration.Slab48

/-!
# Prices for crossing slab ending at 48/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab48b0_valid : slab48b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab48b1_valid : slab48b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab48b2_valid : slab48b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab48b3_valid : slab48b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab48_valid : slab48.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab48, List.all_append, slab48b0_valid,
    slab48b1_valid,
    slab48b2_valid,
    slab48b3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
