module

public import ProphetSeparation.Calibration.ShapeData146

/-!
# Normalized survival on block 146

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init146 : initial 146 prefix146_0 = true := by
  decide +kernel

theorem reached146_0 : Reached heights 146 prefix146_0 :=
  .start init146

theorem pass146_1 : pass heights 146 prefix146_0 suffix146_1 prefix146_1 = true := by
  decide +kernel

theorem reached146_1 : Reached heights 146 prefix146_1 :=
  .next reached146_0 pass146_1

theorem close146 : ClosedBlock heights 146 :=
  ⟨prefix146_1, reached146_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
