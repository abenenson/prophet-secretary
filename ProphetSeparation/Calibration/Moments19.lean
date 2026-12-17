module

public import ProphetSeparation.Calibration.Row19

/-!
# Moment enclosures at crossing 19/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row19b0_valid : row19b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row19b1_valid : row19b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row19b2_valid : row19b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row19b3_valid : row19b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row19b4_valid : row19b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row19b5_valid : row19b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row19_valid : row19.all (fun v ↦ v.valid primitives) = true := by
  simp only [row19, List.all_append, row19b0_valid,
    row19b1_valid,
    row19b2_valid,
    row19b3_valid,
    row19b4_valid,
    row19b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
