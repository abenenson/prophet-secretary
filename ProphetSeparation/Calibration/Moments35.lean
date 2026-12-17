module

public import ProphetSeparation.Calibration.Row35

/-!
# Moment enclosures at crossing 35/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row35b0_valid : row35b0.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row35b1_valid : row35b1.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row35b2_valid : row35b2.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row35b3_valid : row35b3.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row35b4_valid : row35b4.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row35b5_valid : row35b5.all (fun v ↦ v.valid primitives) = true := by
  decide +kernel

theorem row35_valid : row35.all (fun v ↦ v.valid primitives) = true := by
  simp only [row35, List.all_append, row35b0_valid,
    row35b1_valid,
    row35b2_valid,
    row35b3_valid,
    row35b4_valid,
    row35b5_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
