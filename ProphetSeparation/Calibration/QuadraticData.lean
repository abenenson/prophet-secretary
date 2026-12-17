module

public import ProphetSeparation.Calibration.QuadraticTest

/-!
# Quadratic tests on intervals 0 through 1024

Generated certificate data; every inequality is checked by the Lean kernel.
-/

public section

namespace ProphetSeparation.Calibration.Quadratic

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem checked0 : batch 0 205 = true := by
  decide +kernel

theorem checked1 : batch 205 205 = true := by
  decide +kernel

theorem checked2 : batch 410 205 = true := by
  decide +kernel

theorem checked3 : batch 615 205 = true := by
  decide +kernel

theorem checked4 : batch 820 205 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Quadratic
