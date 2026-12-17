module

public import ProphetSeparation.Calibration.ShapeData151

/-!
# Normalized survival on block 151

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init151 : initial 151 prefix151_0 = true := by
  decide +kernel

theorem reached151_0 : Reached heights 151 prefix151_0 :=
  .start init151

theorem pass151_1 : pass heights 151 prefix151_0 suffix151_1 prefix151_1 = true := by
  decide +kernel

theorem reached151_1 : Reached heights 151 prefix151_1 :=
  .next reached151_0 pass151_1

theorem close151 : ClosedBlock heights 151 :=
  ⟨prefix151_1, reached151_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
