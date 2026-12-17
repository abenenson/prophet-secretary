module

public import ProphetSeparation.Calibration.Row11

/-!
# Moment enclosures at crossing 11/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row11b0_valid : row11b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row11b1_valid : row11b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row11b2_valid : row11b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row11b3_valid : row11b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row11b4_valid : row11b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row11b5_valid : row11b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row11_valid : row11.all (fun v ↦ v.valid primitives) = true := by
  simp only [row11, List.all_append, row11b0_valid,
    row11b1_valid,
    row11b2_valid,
    row11b3_valid,
    row11b4_valid,
    row11b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
