module

public import ProphetSeparation.Calibration.ShapeData150

/-!
# Normalized survival on block 150

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init150 : initial 150 prefix150_0 = true := by
  decide +kernel

theorem reached150_0 : Reached heights 150 prefix150_0 :=
  .start init150

theorem pass150_1 : pass heights 150 prefix150_0 suffix150_1 prefix150_1 = true := by
  decide +kernel

theorem reached150_1 : Reached heights 150 prefix150_1 :=
  .next reached150_0 pass150_1

theorem close150 : ClosedBlock heights 150 :=
  ⟨prefix150_1, reached150_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
