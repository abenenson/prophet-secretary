module

public import ProphetSeparation.Calibration.Row40

/-!
# Moment enclosures at crossing 40/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row40b0_valid : row40b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row40b1_valid : row40b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row40b2_valid : row40b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row40b3_valid : row40b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row40b4_valid : row40b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row40b5_valid : row40b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row40_valid : row40.all (fun v ↦ v.valid primitives) = true := by
  simp only [row40, List.all_append, row40b0_valid,
    row40b1_valid,
    row40b2_valid,
    row40b3_valid,
    row40b4_valid,
    row40b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
