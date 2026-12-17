module

public import ProphetSeparation.Calibration.Row28

/-!
# Moment enclosures at crossing 28/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row28b0_valid : row28b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row28b1_valid : row28b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row28b2_valid : row28b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row28b3_valid : row28b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row28b4_valid : row28b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row28b5_valid : row28b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row28_valid : row28.all (fun v ↦ v.valid primitives) = true := by
  simp only [row28, List.all_append, row28b0_valid,
    row28b1_valid,
    row28b2_valid,
    row28b3_valid,
    row28b4_valid,
    row28b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
