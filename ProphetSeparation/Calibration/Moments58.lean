module

public import ProphetSeparation.Calibration.Row58

/-!
# Moment enclosures at crossing 58/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row58b0_valid : row58b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row58b1_valid : row58b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row58_valid : row58.all (fun v ↦ v.valid primitives) = true := by
  simp only [row58, List.all_append, row58b0_valid,
    row58b1_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
