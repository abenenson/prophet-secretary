module

public import ProphetSeparation.Calibration.Row41

/-!
# Moment enclosures at crossing 41/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row41b0_valid : row41b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row41b1_valid : row41b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row41b2_valid : row41b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row41b3_valid : row41b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row41b4_valid : row41b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row41b5_valid : row41b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row41_valid : row41.all (fun v ↦ v.valid primitives) = true := by
  simp only [row41, List.all_append, row41b0_valid,
    row41b1_valid,
    row41b2_valid,
    row41b3_valid,
    row41b4_valid,
    row41b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
