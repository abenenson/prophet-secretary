module

public import ProphetSeparation.Calibration.Slab28

/-!
# Prices for crossing slab ending at 28/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab28b0_valid : slab28b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab28b1_valid : slab28b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab28b2_valid : slab28b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab28b3_valid : slab28b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab28b4_valid : slab28b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab28b5_valid : slab28b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab28_valid : slab28.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab28, List.all_append, slab28b0_valid,
    slab28b1_valid,
    slab28b2_valid,
    slab28b3_valid,
    slab28b4_valid,
    slab28b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
