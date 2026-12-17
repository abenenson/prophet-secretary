module

public import ProphetSeparation.Calibration.Row24

/-!
# Moment enclosures at crossing 24/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row24b0_valid : row24b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row24b1_valid : row24b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row24b2_valid : row24b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row24b3_valid : row24b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row24b4_valid : row24b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row24b5_valid : row24b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row24_valid : row24.all (fun v ↦ v.valid primitives) = true := by
  simp only [row24, List.all_append, row24b0_valid,
    row24b1_valid,
    row24b2_valid,
    row24b3_valid,
    row24b4_valid,
    row24b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
