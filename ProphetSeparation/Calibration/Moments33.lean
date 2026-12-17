module

public import ProphetSeparation.Calibration.Row33

/-!
# Moment enclosures at crossing 33/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row33b0_valid : row33b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row33b1_valid : row33b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row33b2_valid : row33b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row33b3_valid : row33b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row33b4_valid : row33b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row33b5_valid : row33b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row33_valid : row33.all (fun v ↦ v.valid primitives) = true := by
  simp only [row33, List.all_append, row33b0_valid,
    row33b1_valid,
    row33b2_valid,
    row33b3_valid,
    row33b4_valid,
    row33b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
