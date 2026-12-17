module

public import ProphetSeparation.Calibration.Row14

/-!
# Moment enclosures at crossing 14/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row14b0_valid : row14b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row14b1_valid : row14b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row14b2_valid : row14b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row14b3_valid : row14b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row14b4_valid : row14b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row14b5_valid : row14b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row14_valid : row14.all (fun v ↦ v.valid primitives) = true := by
  simp only [row14, List.all_append, row14b0_valid,
    row14b1_valid,
    row14b2_valid,
    row14b3_valid,
    row14b4_valid,
    row14b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
