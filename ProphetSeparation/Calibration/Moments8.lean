module

public import ProphetSeparation.Calibration.Row8

/-!
# Moment enclosures at crossing 8/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row8b0_valid : row8b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row8b1_valid : row8b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row8b2_valid : row8b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row8b3_valid : row8b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row8b4_valid : row8b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row8b5_valid : row8b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row8_valid : row8.all (fun v ↦ v.valid primitives) = true := by
  simp only [row8, List.all_append, row8b0_valid,
    row8b1_valid,
    row8b2_valid,
    row8b3_valid,
    row8b4_valid,
    row8b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
