module

public import ProphetSeparation.Calibration.Row15

/-!
# Moment enclosures at crossing 15/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row15b0_valid : row15b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row15b1_valid : row15b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row15b2_valid : row15b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row15b3_valid : row15b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row15b4_valid : row15b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row15b5_valid : row15b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row15_valid : row15.all (fun v ↦ v.valid primitives) = true := by
  simp only [row15, List.all_append, row15b0_valid,
    row15b1_valid,
    row15b2_valid,
    row15b3_valid,
    row15b4_valid,
    row15b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
