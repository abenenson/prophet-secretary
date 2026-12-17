module

public import ProphetSeparation.Calibration.ShapeData158

/-!
# Normalized survival on block 158

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init158 : initial 158 prefix158_0 = true := by
  decide +kernel

theorem reached158_0 : Reached heights 158 prefix158_0 :=
  .start init158

theorem pass158_1 : pass heights 158 prefix158_0 suffix158_1 prefix158_1 = true := by
  decide +kernel

theorem reached158_1 : Reached heights 158 prefix158_1 :=
  .next reached158_0 pass158_1

theorem pass158_2 : pass heights 158 prefix158_1 suffix158_2 prefix158_2 = true := by
  decide +kernel

theorem reached158_2 : Reached heights 158 prefix158_2 :=
  .next reached158_1 pass158_2

theorem close158 : ClosedBlock heights 158 :=
  ⟨prefix158_2, reached158_2, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
