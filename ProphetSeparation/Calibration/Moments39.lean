module

public import ProphetSeparation.Calibration.Row39

/-!
# Moment enclosures at crossing 39/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row39b0_valid : row39b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row39b1_valid : row39b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row39b2_valid : row39b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row39b3_valid : row39b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row39b4_valid : row39b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row39b5_valid : row39b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row39_valid : row39.all (fun v ↦ v.valid primitives) = true := by
  simp only [row39, List.all_append, row39b0_valid,
    row39b1_valid,
    row39b2_valid,
    row39b3_valid,
    row39b4_valid,
    row39b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
