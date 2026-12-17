module

public import ProphetSeparation.Calibration.ShapeData148

/-!
# Normalized survival on block 148

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init148 : initial 148 prefix148_0 = true := by
  decide +kernel

theorem reached148_0 : Reached heights 148 prefix148_0 :=
  .start init148

theorem pass148_1 : pass heights 148 prefix148_0 suffix148_1 prefix148_1 = true := by
  decide +kernel

theorem reached148_1 : Reached heights 148 prefix148_1 :=
  .next reached148_0 pass148_1

theorem close148 : ClosedBlock heights 148 :=
  ⟨prefix148_1, reached148_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
