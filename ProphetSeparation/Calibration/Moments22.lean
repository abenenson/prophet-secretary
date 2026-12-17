module

public import ProphetSeparation.Calibration.Row22

/-!
# Moment enclosures at crossing 22/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row22b0_valid : row22b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row22b1_valid : row22b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row22b2_valid : row22b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row22b3_valid : row22b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row22b4_valid : row22b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row22b5_valid : row22b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row22_valid : row22.all (fun v ↦ v.valid primitives) = true := by
  simp only [row22, List.all_append, row22b0_valid,
    row22b1_valid,
    row22b2_valid,
    row22b3_valid,
    row22b4_valid,
    row22b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
