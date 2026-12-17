module

public import ProphetSeparation.Calibration.Row25

/-!
# Moment enclosures at crossing 25/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row25b0_valid : row25b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row25b1_valid : row25b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row25b2_valid : row25b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row25b3_valid : row25b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row25b4_valid : row25b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row25b5_valid : row25b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row25_valid : row25.all (fun v ↦ v.valid primitives) = true := by
  simp only [row25, List.all_append, row25b0_valid,
    row25b1_valid,
    row25b2_valid,
    row25b3_valid,
    row25b4_valid,
    row25b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
