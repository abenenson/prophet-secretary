module

public import ProphetSeparation.Calibration.Slab53

/-!
# Prices for crossing slab ending at 53/64

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem slab53b0_valid : slab53b0.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab53b1_valid : slab53b1.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab53b2_valid : slab53b2.all (fun a ↦ a.all 0 columns) = true := by
  decide +kernel

theorem slab53_valid : slab53.all (fun a ↦ a.all 0 columns) = true := by
  simp only [slab53, List.all_append, slab53b0_valid,
    slab53b1_valid,
    slab53b2_valid, Bool.and_true]

end ProphetSeparation.Calibration.Grid
