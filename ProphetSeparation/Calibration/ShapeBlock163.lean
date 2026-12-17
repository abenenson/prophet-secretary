module

public import ProphetSeparation.Calibration.ShapeData163

/-!
# Normalized survival on block 163

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init163 : initial 163 prefix163_0 = true := by
  decide +kernel

theorem reached163_0 : Reached heights 163 prefix163_0 :=
  .start init163

theorem pass163_1 : pass heights 163 prefix163_0 suffix163_1 prefix163_1 = true := by
  decide +kernel

theorem reached163_1 : Reached heights 163 prefix163_1 :=
  .next reached163_0 pass163_1

theorem pass163_2 : pass heights 163 prefix163_1 suffix163_2 prefix163_2 = true := by
  decide +kernel

theorem reached163_2 : Reached heights 163 prefix163_2 :=
  .next reached163_1 pass163_2

theorem pass163_3 : pass heights 163 prefix163_2 suffix163_3 prefix163_3 = true := by
  decide +kernel

theorem reached163_3 : Reached heights 163 prefix163_3 :=
  .next reached163_2 pass163_3

theorem close163 : ClosedBlock heights 163 :=
  ⟨prefix163_3, reached163_3, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
