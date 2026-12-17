module

public import ProphetSeparation.Calibration.ShapeData154

/-!
# Normalized survival on block 154

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init154 : initial 154 prefix154_0 = true := by
  decide +kernel

theorem reached154_0 : Reached heights 154 prefix154_0 :=
  .start init154

theorem pass154_1 : pass heights 154 prefix154_0 suffix154_1 prefix154_1 = true := by
  decide +kernel

theorem reached154_1 : Reached heights 154 prefix154_1 :=
  .next reached154_0 pass154_1

theorem pass154_2 : pass heights 154 prefix154_1 suffix154_2 prefix154_2 = true := by
  decide +kernel

theorem reached154_2 : Reached heights 154 prefix154_2 :=
  .next reached154_1 pass154_2

theorem close154 : ClosedBlock heights 154 :=
  ⟨prefix154_2, reached154_2, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
