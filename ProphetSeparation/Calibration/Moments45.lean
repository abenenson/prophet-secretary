module

public import ProphetSeparation.Calibration.Row45

/-!
# Moment enclosures at crossing 45/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row45b0_valid : row45b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row45b1_valid : row45b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row45b2_valid : row45b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row45b3_valid : row45b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row45b4_valid : row45b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row45_valid : row45.all (fun v ↦ v.valid primitives) = true := by
  simp only [row45, List.all_append, row45b0_valid,
    row45b1_valid,
    row45b2_valid,
    row45b3_valid,
    row45b4_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
