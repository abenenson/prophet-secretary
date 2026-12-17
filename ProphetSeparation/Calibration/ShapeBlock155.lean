module

public import ProphetSeparation.Calibration.ShapeData155

/-!
# Normalized survival on block 155

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init155 : initial 155 prefix155_0 = true := by
  decide +kernel

theorem reached155_0 : Reached heights 155 prefix155_0 :=
  .start init155

theorem pass155_1 : pass heights 155 prefix155_0 suffix155_1 prefix155_1 = true := by
  decide +kernel

theorem reached155_1 : Reached heights 155 prefix155_1 :=
  .next reached155_0 pass155_1

theorem pass155_2 : pass heights 155 prefix155_1 suffix155_2 prefix155_2 = true := by
  decide +kernel

theorem reached155_2 : Reached heights 155 prefix155_2 :=
  .next reached155_1 pass155_2

theorem close155 : ClosedBlock heights 155 :=
  ⟨prefix155_2, reached155_2, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
