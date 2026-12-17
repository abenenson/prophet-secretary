module

public import ProphetSeparation.Calibration.Slab44

/-!
# Prices for crossing slab ending at 44/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab44b0_valid : slab44b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab44b1_valid : slab44b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab44b2_valid : slab44b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab44b3_valid : slab44b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab44b4_valid : slab44b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab44_valid : slab44.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab44, List.all_append, slab44b0_valid,
    slab44b1_valid,
    slab44b2_valid,
    slab44b3_valid,
    slab44b4_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
