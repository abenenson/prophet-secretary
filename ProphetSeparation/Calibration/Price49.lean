module

public import ProphetSeparation.Calibration.Slab49

/-!
# Prices for crossing slab ending at 49/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab49b0_valid : slab49b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab49b1_valid : slab49b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab49b2_valid : slab49b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab49b3_valid : slab49b3.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab49_valid : slab49.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab49, List.all_append, slab49b0_valid,
    slab49b1_valid,
    slab49b2_valid,
    slab49b3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
