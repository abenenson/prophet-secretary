module

public import ProphetSeparation.Calibration.Row13

/-!
# Moment enclosures at crossing 13/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row13b0_valid : row13b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row13b1_valid : row13b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row13b2_valid : row13b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row13b3_valid : row13b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row13b4_valid : row13b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row13b5_valid : row13b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row13_valid : row13.all (fun v ↦ v.valid primitives) = true := by
  simp only [row13, List.all_append, row13b0_valid,
    row13b1_valid,
    row13b2_valid,
    row13b3_valid,
    row13b4_valid,
    row13b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
