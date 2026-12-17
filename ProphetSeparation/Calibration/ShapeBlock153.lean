module

public import ProphetSeparation.Calibration.ShapeData153

/-!
# Normalized survival on block 153

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init153 : initial 153 prefix153_0 = true := by
  decide +kernel

theorem reached153_0 : Reached heights 153 prefix153_0 :=
  .start init153

theorem pass153_1 : pass heights 153 prefix153_0 suffix153_1 prefix153_1 = true := by
  decide +kernel

theorem reached153_1 : Reached heights 153 prefix153_1 :=
  .next reached153_0 pass153_1

theorem pass153_2 : pass heights 153 prefix153_1 suffix153_2 prefix153_2 = true := by
  decide +kernel

theorem reached153_2 : Reached heights 153 prefix153_2 :=
  .next reached153_1 pass153_2

theorem close153 : ClosedBlock heights 153 :=
  ⟨prefix153_2, reached153_2, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
