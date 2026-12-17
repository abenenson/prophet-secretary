module

public import ProphetSeparation.Calibration.ShapeData147

/-!
# Normalized survival on block 147

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init147 : initial 147 prefix147_0 = true := by
  decide +kernel

theorem reached147_0 : Reached heights 147 prefix147_0 :=
  .start init147

theorem pass147_1 : pass heights 147 prefix147_0 suffix147_1 prefix147_1 = true := by
  decide +kernel

theorem reached147_1 : Reached heights 147 prefix147_1 :=
  .next reached147_0 pass147_1

theorem close147 : ClosedBlock heights 147 :=
  ⟨prefix147_1, reached147_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
