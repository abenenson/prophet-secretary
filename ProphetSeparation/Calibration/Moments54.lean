module

public import ProphetSeparation.Calibration.Row54

/-!
# Moment enclosures at crossing 54/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row54b0_valid : row54b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row54b1_valid : row54b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row54b2_valid : row54b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row54_valid : row54.all (fun v ↦ v.valid primitives) = true := by
  simp only [row54, List.all_append, row54b0_valid,
    row54b1_valid,
    row54b2_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
