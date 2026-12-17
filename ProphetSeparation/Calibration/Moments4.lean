module

public import ProphetSeparation.Calibration.Row4

/-!
# Moment enclosures at crossing 4/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row4b0_valid : row4b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row4b1_valid : row4b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row4b2_valid : row4b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row4b3_valid : row4b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row4b4_valid : row4b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row4b5_valid : row4b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row4_valid : row4.all (fun v ↦ v.valid primitives) = true := by
  simp only [row4, List.all_append, row4b0_valid,
    row4b1_valid,
    row4b2_valid,
    row4b3_valid,
    row4b4_valid,
    row4b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
