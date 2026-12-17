module

public import ProphetSeparation.Calibration.Slab12

/-!
# Prices for crossing slab ending at 12/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab12b0_valid : slab12b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab12b1_valid : slab12b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab12b2_valid : slab12b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab12b3_valid : slab12b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab12b4_valid : slab12b4.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab12b5_valid : slab12b5.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab12_valid : slab12.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab12, List.all_append, slab12b0_valid,
    slab12b1_valid,
    slab12b2_valid,
    slab12b3_valid,
    slab12b4_valid,
    slab12b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
