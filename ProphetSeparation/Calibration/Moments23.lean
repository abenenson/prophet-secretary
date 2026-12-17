module

public import ProphetSeparation.Calibration.Row23

/-!
# Moment enclosures at crossing 23/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row23b0_valid : row23b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row23b1_valid : row23b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row23b2_valid : row23b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row23b3_valid : row23b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row23b4_valid : row23b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row23b5_valid : row23b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row23_valid : row23.all (fun v ↦ v.valid primitives) = true := by
  simp only [row23, List.all_append, row23b0_valid,
    row23b1_valid,
    row23b2_valid,
    row23b3_valid,
    row23b4_valid,
    row23b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
