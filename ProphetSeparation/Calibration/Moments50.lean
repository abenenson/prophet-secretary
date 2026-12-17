module

public import ProphetSeparation.Calibration.Row50

/-!
# Moment enclosures at crossing 50/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row50b0_valid : row50b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row50b1_valid : row50b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row50b2_valid : row50b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row50b3_valid : row50b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row50_valid : row50.all (fun v ↦ v.valid primitives) = true := by
  simp only [row50, List.all_append, row50b0_valid,
    row50b1_valid,
    row50b2_valid,
    row50b3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
