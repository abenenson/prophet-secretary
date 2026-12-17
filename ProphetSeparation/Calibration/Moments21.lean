module

public import ProphetSeparation.Calibration.Row21

/-!
# Moment enclosures at crossing 21/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row21b0_valid : row21b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row21b1_valid : row21b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row21b2_valid : row21b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row21b3_valid : row21b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row21b4_valid : row21b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row21b5_valid : row21b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row21_valid : row21.all (fun v ↦ v.valid primitives) = true := by
  simp only [row21, List.all_append, row21b0_valid,
    row21b1_valid,
    row21b2_valid,
    row21b3_valid,
    row21b4_valid,
    row21b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
