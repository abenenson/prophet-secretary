module

public import ProphetSeparation.Calibration.Row3

/-!
# Moment enclosures at crossing 3/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row3b0_valid : row3b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row3b1_valid : row3b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row3b2_valid : row3b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row3b3_valid : row3b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row3b4_valid : row3b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row3b5_valid : row3b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row3_valid : row3.all (fun v ↦ v.valid primitives) = true := by
  simp only [row3, List.all_append, row3b0_valid,
    row3b1_valid,
    row3b2_valid,
    row3b3_valid,
    row3b4_valid,
    row3b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
