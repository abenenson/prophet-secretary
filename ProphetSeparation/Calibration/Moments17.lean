module

public import ProphetSeparation.Calibration.Row17

/-!
# Moment enclosures at crossing 17/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row17b0_valid : row17b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row17b1_valid : row17b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row17b2_valid : row17b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row17b3_valid : row17b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row17b4_valid : row17b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row17b5_valid : row17b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row17_valid : row17.all (fun v ↦ v.valid primitives) = true := by
  simp only [row17, List.all_append, row17b0_valid,
    row17b1_valid,
    row17b2_valid,
    row17b3_valid,
    row17b4_valid,
    row17b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
