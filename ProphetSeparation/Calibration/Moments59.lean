module

public import ProphetSeparation.Calibration.Row59

/-!
# Moment enclosures at crossing 59/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row59b0_valid : row59b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row59b1_valid : row59b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row59_valid : row59.all (fun v ↦ v.valid primitives) = true := by
  simp only [row59, List.all_append, row59b0_valid,
    row59b1_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
