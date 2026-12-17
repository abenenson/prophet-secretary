module

public import ProphetSeparation.Calibration.Row7

/-!
# Moment enclosures at crossing 7/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row7b0_valid : row7b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row7b1_valid : row7b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row7b2_valid : row7b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row7b3_valid : row7b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row7b4_valid : row7b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row7b5_valid : row7b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row7_valid : row7.all (fun v ↦ v.valid primitives) = true := by
  simp only [row7, List.all_append, row7b0_valid,
    row7b1_valid,
    row7b2_valid,
    row7b3_valid,
    row7b4_valid,
    row7b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
