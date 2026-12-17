module

public import ProphetSeparation.Calibration.ShapeData149

/-!
# Normalized survival on block 149

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init149 : initial 149 prefix149_0 = true := by
  decide +kernel

theorem reached149_0 : Reached heights 149 prefix149_0 :=
  .start init149

theorem pass149_1 : pass heights 149 prefix149_0 suffix149_1 prefix149_1 = true := by
  decide +kernel

theorem reached149_1 : Reached heights 149 prefix149_1 :=
  .next reached149_0 pass149_1

theorem close149 : ClosedBlock heights 149 :=
  ⟨prefix149_1, reached149_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
