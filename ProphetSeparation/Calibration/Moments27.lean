module

public import ProphetSeparation.Calibration.Row27

/-!
# Moment enclosures at crossing 27/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row27b0_valid : row27b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row27b1_valid : row27b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row27b2_valid : row27b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row27b3_valid : row27b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row27b4_valid : row27b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row27b5_valid : row27b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row27_valid : row27.all (fun v ↦ v.valid primitives) = true := by
  simp only [row27, List.all_append, row27b0_valid,
    row27b1_valid,
    row27b2_valid,
    row27b3_valid,
    row27b4_valid,
    row27b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
