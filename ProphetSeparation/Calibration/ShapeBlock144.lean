module

public import ProphetSeparation.Calibration.ShapeData144

/-!
# Normalized survival on block 144

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init144 : initial 144 prefix144_0 = true := by
  decide +kernel

theorem reached144_0 : Reached heights 144 prefix144_0 :=
  .start init144

theorem pass144_1 : pass heights 144 prefix144_0 suffix144_1 prefix144_1 = true := by
  decide +kernel

theorem reached144_1 : Reached heights 144 prefix144_1 :=
  .next reached144_0 pass144_1

theorem close144 : ClosedBlock heights 144 :=
  ⟨prefix144_1, reached144_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
