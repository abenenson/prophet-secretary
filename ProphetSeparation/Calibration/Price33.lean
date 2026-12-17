module

public import ProphetSeparation.Calibration.Slab33

/-!
# Prices for crossing slab ending at 33/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab33b0_valid : slab33b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab33b1_valid : slab33b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab33b2_valid : slab33b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab33b3_valid : slab33b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab33b4_valid : slab33b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab33b5_valid : slab33b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab33_valid : slab33.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab33, List.all_append, slab33b0_valid,
    slab33b1_valid,
    slab33b2_valid,
    slab33b3_valid,
    slab33b4_valid,
    slab33b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
