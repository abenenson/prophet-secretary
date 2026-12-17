module

public import ProphetSeparation.Calibration.Row20

/-!
# Moment enclosures at crossing 20/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row20b0_valid : row20b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row20b1_valid : row20b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row20b2_valid : row20b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row20b3_valid : row20b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row20b4_valid : row20b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row20b5_valid : row20b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row20_valid : row20.all (fun v ↦ v.valid primitives) = true := by
  simp only [row20, List.all_append, row20b0_valid,
    row20b1_valid,
    row20b2_valid,
    row20b3_valid,
    row20b4_valid,
    row20b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
