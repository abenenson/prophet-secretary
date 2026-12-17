module

public import ProphetSeparation.Calibration.Row10

/-!
# Moment enclosures at crossing 10/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row10b0_valid : row10b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row10b1_valid : row10b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row10b2_valid : row10b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row10b3_valid : row10b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row10b4_valid : row10b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row10b5_valid : row10b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row10_valid : row10.all (fun v ↦ v.valid primitives) = true := by
  simp only [row10, List.all_append, row10b0_valid,
    row10b1_valid,
    row10b2_valid,
    row10b3_valid,
    row10b4_valid,
    row10b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
