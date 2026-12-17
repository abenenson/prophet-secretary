module

public import ProphetSeparation.Calibration.Row16

/-!
# Moment enclosures at crossing 16/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row16b0_valid : row16b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row16b1_valid : row16b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row16b2_valid : row16b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row16b3_valid : row16b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row16b4_valid : row16b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row16b5_valid : row16b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row16_valid : row16.all (fun v ↦ v.valid primitives) = true := by
  simp only [row16, List.all_append, row16b0_valid,
    row16b1_valid,
    row16b2_valid,
    row16b3_valid,
    row16b4_valid,
    row16b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
