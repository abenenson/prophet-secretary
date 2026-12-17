module

public import ProphetSeparation.Calibration.Row6

/-!
# Moment enclosures at crossing 6/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row6b0_valid : row6b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row6b1_valid : row6b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row6b2_valid : row6b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row6b3_valid : row6b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row6b4_valid : row6b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row6b5_valid : row6b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row6_valid : row6.all (fun v ↦ v.valid primitives) = true := by
  simp only [row6, List.all_append, row6b0_valid,
    row6b1_valid,
    row6b2_valid,
    row6b3_valid,
    row6b4_valid,
    row6b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
