module

public import ProphetSeparation.Calibration.ShapeData159

/-!
# Normalized survival on block 159

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init159 : initial 159 prefix159_0 = true := by
  decide +kernel

theorem reached159_0 : Reached heights 159 prefix159_0 :=
  .start init159

theorem pass159_1 : pass heights 159 prefix159_0 suffix159_1 prefix159_1 = true := by
  decide +kernel

theorem reached159_1 : Reached heights 159 prefix159_1 :=
  .next reached159_0 pass159_1

theorem pass159_2 : pass heights 159 prefix159_1 suffix159_2 prefix159_2 = true := by
  decide +kernel

theorem reached159_2 : Reached heights 159 prefix159_2 :=
  .next reached159_1 pass159_2

theorem pass159_3 : pass heights 159 prefix159_2 suffix159_3 prefix159_3 = true := by
  decide +kernel

theorem reached159_3 : Reached heights 159 prefix159_3 :=
  .next reached159_2 pass159_3

theorem close159 : ClosedBlock heights 159 :=
  ⟨prefix159_3, reached159_3, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
