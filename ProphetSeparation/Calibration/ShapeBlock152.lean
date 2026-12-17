module

public import ProphetSeparation.Calibration.ShapeData152

/-!
# Normalized survival on block 152

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init152 : initial 152 prefix152_0 = true := by
  decide +kernel

theorem reached152_0 : Reached heights 152 prefix152_0 :=
  .start init152

theorem pass152_1 : pass heights 152 prefix152_0 suffix152_1 prefix152_1 = true := by
  decide +kernel

theorem reached152_1 : Reached heights 152 prefix152_1 :=
  .next reached152_0 pass152_1

theorem pass152_2 : pass heights 152 prefix152_1 suffix152_2 prefix152_2 = true := by
  decide +kernel

theorem reached152_2 : Reached heights 152 prefix152_2 :=
  .next reached152_1 pass152_2

theorem close152 : ClosedBlock heights 152 :=
  ⟨prefix152_2, reached152_2, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
