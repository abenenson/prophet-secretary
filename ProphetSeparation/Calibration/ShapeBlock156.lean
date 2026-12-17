module

public import ProphetSeparation.Calibration.ShapeData156

/-!
# Normalized survival on block 156

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init156 : initial 156 prefix156_0 = true := by
  decide +kernel

theorem reached156_0 : Reached heights 156 prefix156_0 :=
  .start init156

theorem pass156_1 : pass heights 156 prefix156_0 suffix156_1 prefix156_1 = true := by
  decide +kernel

theorem reached156_1 : Reached heights 156 prefix156_1 :=
  .next reached156_0 pass156_1

theorem pass156_2 : pass heights 156 prefix156_1 suffix156_2 prefix156_2 = true := by
  decide +kernel

theorem reached156_2 : Reached heights 156 prefix156_2 :=
  .next reached156_1 pass156_2

theorem close156 : ClosedBlock heights 156 :=
  ⟨prefix156_2, reached156_2, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
