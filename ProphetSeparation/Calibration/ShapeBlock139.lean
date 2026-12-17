module

public import ProphetSeparation.Calibration.ShapeData139

/-!
# Normalized survival on block 139

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Shape

open Grid Mass

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem init139 : initial 139 prefix139_0 = true := by
  decide +kernel

theorem reached139_0 : Reached heights 139 prefix139_0 :=
  .start init139

theorem pass139_1 : pass heights 139 prefix139_0 suffix139_1 prefix139_1 = true := by
  decide +kernel

theorem reached139_1 : Reached heights 139 prefix139_1 :=
  .next reached139_0 pass139_1

theorem close139 : ClosedBlock heights 139 :=
  ⟨prefix139_1, reached139_1, by decide +kernel⟩

end ProphetSeparation.Calibration.Shape
