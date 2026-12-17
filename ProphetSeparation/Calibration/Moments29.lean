module

public import ProphetSeparation.Calibration.Row29

/-!
# Moment enclosures at crossing 29/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row29b0_valid : row29b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row29b1_valid : row29b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row29b2_valid : row29b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row29b3_valid : row29b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row29b4_valid : row29b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row29b5_valid : row29b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row29_valid : row29.all (fun v ↦ v.valid primitives) = true := by
  simp only [row29, List.all_append, row29b0_valid,
    row29b1_valid,
    row29b2_valid,
    row29b3_valid,
    row29b4_valid,
    row29b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
