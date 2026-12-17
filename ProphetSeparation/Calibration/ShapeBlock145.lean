module

public import ProphetSeparation.Calibration.ShapeData145

/-!
# Normalized survival on block 145

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init145 : initial 145 prefix145_0 = true := by
  decide +kernel

theorem reached145_0 : Reached heights 145 prefix145_0 :=
  .start init145

theorem pass145_1 : pass heights 145 prefix145_0 suffix145_1 prefix145_1 = true := by
  decide +kernel

theorem reached145_1 : Reached heights 145 prefix145_1 :=
  .next reached145_0 pass145_1

theorem close145 : ClosedBlock heights 145 :=
  ⟨prefix145_1, reached145_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
