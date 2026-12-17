module

public import ProphetSeparation.Calibration.ShapeData143

/-!
# Normalized survival on block 143

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init143 : initial 143 prefix143_0 = true := by
  decide +kernel

theorem reached143_0 : Reached heights 143 prefix143_0 :=
  .start init143

theorem pass143_1 : pass heights 143 prefix143_0 suffix143_1 prefix143_1 = true := by
  decide +kernel

theorem reached143_1 : Reached heights 143 prefix143_1 :=
  .next reached143_0 pass143_1

theorem close143 : ClosedBlock heights 143 :=
  ⟨prefix143_1, reached143_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
