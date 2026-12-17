module

public import ProphetSeparation.Calibration.Row2

/-!
# Moment enclosures at crossing 2/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row2b0_valid : row2b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row2b1_valid : row2b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row2b2_valid : row2b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row2b3_valid : row2b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row2b4_valid : row2b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row2b5_valid : row2b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row2_valid : row2.all (fun v ↦ v.valid primitives) = true := by
  simp only [row2, List.all_append, row2b0_valid,
    row2b1_valid,
    row2b2_valid,
    row2b3_valid,
    row2b4_valid,
    row2b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
