module

public import ProphetSeparation.Calibration.ShapeData157

/-!
# Normalized survival on block 157

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init157 : initial 157 prefix157_0 = true := by
  decide +kernel

theorem reached157_0 : Reached heights 157 prefix157_0 :=
  .start init157

theorem pass157_1 : pass heights 157 prefix157_0 suffix157_1 prefix157_1 = true := by
  decide +kernel

theorem reached157_1 : Reached heights 157 prefix157_1 :=
  .next reached157_0 pass157_1

theorem pass157_2 : pass heights 157 prefix157_1 suffix157_2 prefix157_2 = true := by
  decide +kernel

theorem reached157_2 : Reached heights 157 prefix157_2 :=
  .next reached157_1 pass157_2

theorem close157 : ClosedBlock heights 157 :=
  ⟨prefix157_2, reached157_2, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
