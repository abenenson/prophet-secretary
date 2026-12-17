module

public import ProphetSeparation.Calibration.Row32

/-!
# Moment enclosures at crossing 32/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row32b0_valid : row32b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row32b1_valid : row32b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row32b2_valid : row32b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row32b3_valid : row32b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row32b4_valid : row32b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row32b5_valid : row32b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row32_valid : row32.all (fun v ↦ v.valid primitives) = true := by
  simp only [row32, List.all_append, row32b0_valid,
    row32b1_valid,
    row32b2_valid,
    row32b3_valid,
    row32b4_valid,
    row32b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
