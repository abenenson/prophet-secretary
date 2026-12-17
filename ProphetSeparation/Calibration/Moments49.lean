module

public import ProphetSeparation.Calibration.Row49

/-!
# Moment enclosures at crossing 49/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row49b0_valid : row49b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row49b1_valid : row49b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row49b2_valid : row49b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row49b3_valid : row49b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row49_valid : row49.all (fun v ↦ v.valid primitives) = true := by
  simp only [row49, List.all_append, row49b0_valid,
    row49b1_valid,
    row49b2_valid,
    row49b3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
