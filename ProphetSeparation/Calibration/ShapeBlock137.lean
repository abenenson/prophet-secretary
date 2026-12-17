module

public import ProphetSeparation.Calibration.ShapeData137

/-!
# Normalized survival on block 137

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init137 : initial 137 prefix137_0 = true := by
  decide +kernel

theorem reached137_0 : Reached heights 137 prefix137_0 :=
  .start init137

theorem close137 : ClosedBlock heights 137 :=
  ⟨prefix137_0, reached137_0, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
