module

public import ProphetSeparation.Calibration.Row38

/-!
# Moment enclosures at crossing 38/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row38b0_valid : row38b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row38b1_valid : row38b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row38b2_valid : row38b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row38b3_valid : row38b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row38b4_valid : row38b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row38b5_valid : row38b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row38_valid : row38.all (fun v ↦ v.valid primitives) = true := by
  simp only [row38, List.all_append, row38b0_valid,
    row38b1_valid,
    row38b2_valid,
    row38b3_valid,
    row38b4_valid,
    row38b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
