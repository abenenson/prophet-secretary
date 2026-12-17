module

public import ProphetSeparation.Calibration.Row12

/-!
# Moment enclosures at crossing 12/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row12b0_valid : row12b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row12b1_valid : row12b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row12b2_valid : row12b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row12b3_valid : row12b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row12b4_valid : row12b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row12b5_valid : row12b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row12_valid : row12.all (fun v ↦ v.valid primitives) = true := by
  simp only [row12, List.all_append, row12b0_valid,
    row12b1_valid,
    row12b2_valid,
    row12b3_valid,
    row12b4_valid,
    row12b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
