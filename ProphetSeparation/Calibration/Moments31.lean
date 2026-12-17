module

public import ProphetSeparation.Calibration.Row31

/-!
# Moment enclosures at crossing 31/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row31b0_valid : row31b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row31b1_valid : row31b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row31b2_valid : row31b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row31b3_valid : row31b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row31b4_valid : row31b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row31b5_valid : row31b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row31_valid : row31.all (fun v ↦ v.valid primitives) = true := by
  simp only [row31, List.all_append, row31b0_valid,
    row31b1_valid,
    row31b2_valid,
    row31b3_valid,
    row31b4_valid,
    row31b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
