module

public import ProphetSeparation.Calibration.Row5

/-!
# Moment enclosures at crossing 5/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row5b0_valid : row5b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row5b1_valid : row5b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row5b2_valid : row5b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row5b3_valid : row5b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row5b4_valid : row5b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row5b5_valid : row5b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row5_valid : row5.all (fun v ↦ v.valid primitives) = true := by
  simp only [row5, List.all_append, row5b0_valid,
    row5b1_valid,
    row5b2_valid,
    row5b3_valid,
    row5b4_valid,
    row5b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
