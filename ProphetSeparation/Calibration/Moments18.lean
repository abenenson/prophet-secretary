module

public import ProphetSeparation.Calibration.Row18

/-!
# Moment enclosures at crossing 18/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row18b0_valid : row18b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row18b1_valid : row18b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row18b2_valid : row18b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row18b3_valid : row18b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row18b4_valid : row18b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row18b5_valid : row18b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row18_valid : row18.all (fun v ↦ v.valid primitives) = true := by
  simp only [row18, List.all_append, row18b0_valid,
    row18b1_valid,
    row18b2_valid,
    row18b3_valid,
    row18b4_valid,
    row18b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
