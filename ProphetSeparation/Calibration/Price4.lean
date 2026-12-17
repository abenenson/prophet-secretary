module

public import ProphetSeparation.Calibration.Slab4

/-!
# Prices for crossing slab ending at 4/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab4b0_valid : slab4b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab4b1_valid : slab4b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab4b2_valid : slab4b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab4b3_valid : slab4b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab4b4_valid : slab4b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab4b5_valid : slab4b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab4_valid : slab4.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab4, List.all_append, slab4b0_valid,
    slab4b1_valid,
    slab4b2_valid,
    slab4b3_valid,
    slab4b4_valid,
    slab4b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
