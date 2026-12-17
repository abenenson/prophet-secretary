module

public import ProphetSeparation.Calibration.Row51

/-!
# Moment enclosures at crossing 51/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row51b0_valid : row51b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row51b1_valid : row51b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row51b2_valid : row51b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row51b3_valid : row51b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row51_valid : row51.all (fun v ↦ v.valid primitives) = true := by
  simp only [row51, List.all_append, row51b0_valid,
    row51b1_valid,
    row51b2_valid,
    row51b3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
