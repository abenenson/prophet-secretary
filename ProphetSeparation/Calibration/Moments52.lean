module

public import ProphetSeparation.Calibration.Row52

/-!
# Moment enclosures at crossing 52/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row52b0_valid : row52b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row52b1_valid : row52b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row52b2_valid : row52b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row52_valid : row52.all (fun v ↦ v.valid primitives) = true := by
  simp only [row52, List.all_append, row52b0_valid,
    row52b1_valid,
    row52b2_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
