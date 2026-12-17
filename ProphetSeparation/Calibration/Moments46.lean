module

public import ProphetSeparation.Calibration.Row46

/-!
# Moment enclosures at crossing 46/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row46b0_valid : row46b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row46b1_valid : row46b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row46b2_valid : row46b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row46b3_valid : row46b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row46b4_valid : row46b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row46_valid : row46.all (fun v ↦ v.valid primitives) = true := by
  simp only [row46, List.all_append, row46b0_valid,
    row46b1_valid,
    row46b2_valid,
    row46b3_valid,
    row46b4_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
