module

public import ProphetSeparation.Calibration.Row37

/-!
# Moment enclosures at crossing 37/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row37b0_valid : row37b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row37b1_valid : row37b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row37b2_valid : row37b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row37b3_valid : row37b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row37b4_valid : row37b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row37b5_valid : row37b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row37_valid : row37.all (fun v ↦ v.valid primitives) = true := by
  simp only [row37, List.all_append, row37b0_valid,
    row37b1_valid,
    row37b2_valid,
    row37b3_valid,
    row37b4_valid,
    row37b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
