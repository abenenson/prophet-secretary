module

public import ProphetSeparation.Calibration.ShapeData140

/-!
# Normalized survival on block 140

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init140 : initial 140 prefix140_0 = true := by
  decide +kernel

theorem reached140_0 : Reached heights 140 prefix140_0 :=
  .start init140

theorem pass140_1 : pass heights 140 prefix140_0 suffix140_1 prefix140_1 = true := by
  decide +kernel

theorem reached140_1 : Reached heights 140 prefix140_1 :=
  .next reached140_0 pass140_1

theorem close140 : ClosedBlock heights 140 :=
  ⟨prefix140_1, reached140_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
