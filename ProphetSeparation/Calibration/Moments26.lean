module

public import ProphetSeparation.Calibration.Row26

/-!
# Moment enclosures at crossing 26/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row26b0_valid : row26b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row26b1_valid : row26b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row26b2_valid : row26b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row26b3_valid : row26b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row26b4_valid : row26b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row26b5_valid : row26b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row26_valid : row26.all (fun v ↦ v.valid primitives) = true := by
  simp only [row26, List.all_append, row26b0_valid,
    row26b1_valid,
    row26b2_valid,
    row26b3_valid,
    row26b4_valid,
    row26b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
