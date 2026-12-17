module

public import ProphetSeparation.Calibration.ShapeData141

/-!
# Normalized survival on block 141

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init141 : initial 141 prefix141_0 = true := by
  decide +kernel

theorem reached141_0 : Reached heights 141 prefix141_0 :=
  .start init141

theorem pass141_1 : pass heights 141 prefix141_0 suffix141_1 prefix141_1 = true := by
  decide +kernel

theorem reached141_1 : Reached heights 141 prefix141_1 :=
  .next reached141_0 pass141_1

theorem close141 : ClosedBlock heights 141 :=
  ⟨prefix141_1, reached141_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
