module

public import ProphetSeparation.Calibration.Row44

/-!
# Moment enclosures at crossing 44/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row44b0_valid : row44b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row44b1_valid : row44b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row44b2_valid : row44b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row44b3_valid : row44b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row44b4_valid : row44b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row44_valid : row44.all (fun v ↦ v.valid primitives) = true := by
  simp only [row44, List.all_append, row44b0_valid,
    row44b1_valid,
    row44b2_valid,
    row44b3_valid,
    row44b4_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
