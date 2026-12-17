module

public import ProphetSeparation.Calibration.Row47

/-!
# Moment enclosures at crossing 47/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row47b0_valid : row47b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row47b1_valid : row47b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row47b2_valid : row47b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row47b3_valid : row47b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row47_valid : row47.all (fun v ↦ v.valid primitives) = true := by
  simp only [row47, List.all_append, row47b0_valid,
    row47b1_valid,
    row47b2_valid,
    row47b3_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
