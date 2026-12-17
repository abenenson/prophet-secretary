module

public import ProphetSeparation.Calibration.ShapeData161

/-!
# Normalized survival on block 161

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init161 : initial 161 prefix161_0 = true := by
  decide +kernel

theorem reached161_0 : Reached heights 161 prefix161_0 :=
  .start init161

theorem pass161_1 : pass heights 161 prefix161_0 suffix161_1 prefix161_1 = true := by
  decide +kernel

theorem reached161_1 : Reached heights 161 prefix161_1 :=
  .next reached161_0 pass161_1

theorem pass161_2 : pass heights 161 prefix161_1 suffix161_2 prefix161_2 = true := by
  decide +kernel

theorem reached161_2 : Reached heights 161 prefix161_2 :=
  .next reached161_1 pass161_2

theorem pass161_3 : pass heights 161 prefix161_2 suffix161_3 prefix161_3 = true := by
  decide +kernel

theorem reached161_3 : Reached heights 161 prefix161_3 :=
  .next reached161_2 pass161_3

theorem close161 : ClosedBlock heights 161 :=
  ⟨prefix161_3, reached161_3, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
