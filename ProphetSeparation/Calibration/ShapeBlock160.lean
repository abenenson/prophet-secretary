module

public import ProphetSeparation.Calibration.ShapeData160

/-!
# Normalized survival on block 160

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init160 : initial 160 prefix160_0 = true := by
  decide +kernel

theorem reached160_0 : Reached heights 160 prefix160_0 :=
  .start init160

theorem pass160_1 : pass heights 160 prefix160_0 suffix160_1 prefix160_1 = true := by
  decide +kernel

theorem reached160_1 : Reached heights 160 prefix160_1 :=
  .next reached160_0 pass160_1

theorem pass160_2 : pass heights 160 prefix160_1 suffix160_2 prefix160_2 = true := by
  decide +kernel

theorem reached160_2 : Reached heights 160 prefix160_2 :=
  .next reached160_1 pass160_2

theorem pass160_3 : pass heights 160 prefix160_2 suffix160_3 prefix160_3 = true := by
  decide +kernel

theorem reached160_3 : Reached heights 160 prefix160_3 :=
  .next reached160_2 pass160_3

theorem close160 : ClosedBlock heights 160 :=
  ⟨prefix160_3, reached160_3, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
