module

public import ProphetSeparation.Calibration.ShapeData162

/-!
# Normalized survival on block 162

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init162 : initial 162 prefix162_0 = true := by
  decide +kernel

theorem reached162_0 : Reached heights 162 prefix162_0 :=
  .start init162

theorem pass162_1 : pass heights 162 prefix162_0 suffix162_1 prefix162_1 = true := by
  decide +kernel

theorem reached162_1 : Reached heights 162 prefix162_1 :=
  .next reached162_0 pass162_1

theorem pass162_2 : pass heights 162 prefix162_1 suffix162_2 prefix162_2 = true := by
  decide +kernel

theorem reached162_2 : Reached heights 162 prefix162_2 :=
  .next reached162_1 pass162_2

theorem pass162_3 : pass heights 162 prefix162_2 suffix162_3 prefix162_3 = true := by
  decide +kernel

theorem reached162_3 : Reached heights 162 prefix162_3 :=
  .next reached162_2 pass162_3

theorem close162 : ClosedBlock heights 162 :=
  ⟨prefix162_3, reached162_3, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
