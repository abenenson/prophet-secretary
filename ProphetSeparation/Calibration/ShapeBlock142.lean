module

public import ProphetSeparation.Calibration.ShapeData142

/-!
# Normalized survival on block 142

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init142 : initial 142 prefix142_0 = true := by
  decide +kernel

theorem reached142_0 : Reached heights 142 prefix142_0 :=
  .start init142

theorem pass142_1 : pass heights 142 prefix142_0 suffix142_1 prefix142_1 = true := by
  decide +kernel

theorem reached142_1 : Reached heights 142 prefix142_1 :=
  .next reached142_0 pass142_1

theorem close142 : ClosedBlock heights 142 :=
  ⟨prefix142_1, reached142_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
