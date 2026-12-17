module

public import ProphetSeparation.Calibration.Row36

/-!
# Moment enclosures at crossing 36/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row36b0_valid : row36b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row36b1_valid : row36b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row36b2_valid : row36b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row36b3_valid : row36b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row36b4_valid : row36b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row36b5_valid : row36b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row36_valid : row36.all (fun v ↦ v.valid primitives) = true := by
  simp only [row36, List.all_append, row36b0_valid,
    row36b1_valid,
    row36b2_valid,
    row36b3_valid,
    row36b4_valid,
    row36b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
