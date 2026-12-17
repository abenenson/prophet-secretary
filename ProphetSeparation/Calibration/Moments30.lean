module

public import ProphetSeparation.Calibration.Row30

/-!
# Moment enclosures at crossing 30/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row30b0_valid : row30b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row30b1_valid : row30b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row30b2_valid : row30b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row30b3_valid : row30b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row30b4_valid : row30b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row30b5_valid : row30b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row30_valid : row30.all (fun v ↦ v.valid primitives) = true := by
  simp only [row30, List.all_append, row30b0_valid,
    row30b1_valid,
    row30b2_valid,
    row30b3_valid,
    row30b4_valid,
    row30b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
