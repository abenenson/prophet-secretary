module

public import ProphetSeparation.Calibration.Row43

/-!
# Moment enclosures at crossing 43/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row43b0_valid : row43b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row43b1_valid : row43b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row43b2_valid : row43b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row43b3_valid : row43b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row43b4_valid : row43b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row43_valid : row43.all (fun v ↦ v.valid primitives) = true := by
  simp only [row43, List.all_append, row43b0_valid,
    row43b1_valid,
    row43b2_valid,
    row43b3_valid,
    row43b4_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
