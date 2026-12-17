module

public import ProphetSeparation.Calibration.ShapeData138

/-!
# Normalized survival on block 138

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init138 : initial 138 prefix138_0 = true := by
  decide +kernel

theorem reached138_0 : Reached heights 138 prefix138_0 :=
  .start init138

theorem pass138_1 : pass heights 138 prefix138_0 suffix138_1 prefix138_1 = true := by
  decide +kernel

theorem reached138_1 : Reached heights 138 prefix138_1 :=
  .next reached138_0 pass138_1

theorem close138 : ClosedBlock heights 138 :=
  ⟨prefix138_1, reached138_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
