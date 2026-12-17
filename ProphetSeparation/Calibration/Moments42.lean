module

public import ProphetSeparation.Calibration.Row42

/-!
# Moment enclosures at crossing 42/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row42b0_valid : row42b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row42b1_valid : row42b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row42b2_valid : row42b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row42b3_valid : row42b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row42b4_valid : row42b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row42b5_valid : row42b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row42_valid : row42.all (fun v ↦ v.valid primitives) = true := by
  simp only [row42, List.all_append, row42b0_valid,
    row42b1_valid,
    row42b2_valid,
    row42b3_valid,
    row42b4_valid,
    row42b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
