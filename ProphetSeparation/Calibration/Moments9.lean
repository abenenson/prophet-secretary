module

public import ProphetSeparation.Calibration.Row9

/-!
# Moment enclosures at crossing 9/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row9b0_valid : row9b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row9b1_valid : row9b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row9b2_valid : row9b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row9b3_valid : row9b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row9b4_valid : row9b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row9b5_valid : row9b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row9_valid : row9.all (fun v ↦ v.valid primitives) = true := by
  simp only [row9, List.all_append, row9b0_valid,
    row9b1_valid,
    row9b2_valid,
    row9b3_valid,
    row9b4_valid,
    row9b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
