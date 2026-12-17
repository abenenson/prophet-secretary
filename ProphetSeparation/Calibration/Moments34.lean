module

public import ProphetSeparation.Calibration.Row34

/-!
# Moment enclosures at crossing 34/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row34b0_valid : row34b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row34b1_valid : row34b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row34b2_valid : row34b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row34b3_valid : row34b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row34b4_valid : row34b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row34b5_valid : row34b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row34_valid : row34.all (fun v ↦ v.valid primitives) = true := by
  simp only [row34, List.all_append, row34b0_valid,
    row34b1_valid,
    row34b2_valid,
    row34b3_valid,
    row34b4_valid,
    row34b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
