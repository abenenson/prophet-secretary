module

public import ProphetSeparation.Calibration.Row55

/-!
# Moment enclosures at crossing 55/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row55b0_valid : row55b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row55b1_valid : row55b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row55b2_valid : row55b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row55_valid : row55.all (fun v ↦ v.valid primitives) = true := by
  simp only [row55, List.all_append, row55b0_valid,
    row55b1_valid,
    row55b2_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
