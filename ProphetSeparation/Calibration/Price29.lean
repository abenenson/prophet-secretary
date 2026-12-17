module

public import ProphetSeparation.Calibration.Slab29

/-!
# Prices for crossing slab ending at 29/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab29b0_valid : slab29b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab29b1_valid : slab29b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab29b2_valid : slab29b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab29b3_valid : slab29b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab29b4_valid : slab29b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab29b5_valid : slab29b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab29_valid : slab29.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab29, List.all_append, slab29b0_valid,
    slab29b1_valid,
    slab29b2_valid,
    slab29b3_valid,
    slab29b4_valid,
    slab29b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
