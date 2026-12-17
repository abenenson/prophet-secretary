module

public import ProphetSeparation.Calibration.Slab42

/-!
# Prices for crossing slab ending at 42/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab42b0_valid : slab42b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab42b1_valid : slab42b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab42b2_valid : slab42b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab42b3_valid : slab42b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab42b4_valid : slab42b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab42b5_valid : slab42b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab42_valid : slab42.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab42, List.all_append, slab42b0_valid,
    slab42b1_valid,
    slab42b2_valid,
    slab42b3_valid,
    slab42b4_valid,
    slab42b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
