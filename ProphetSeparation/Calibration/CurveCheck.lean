module

public import ProphetSeparation.Calibration.CurveData

/-!
# Rational checks of the nominal curve data

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem knots_checked : every (goodKnot qC) 33 = true := by
  decide +kernel

theorem order_checked : every (fallingKnot qC) 32 = true := by
  decide +kernel

theorem balance_checked : balance qC = true := by
  decide +kernel

theorem nodes_checked : every (node qC signals) 257 = true := by
  decide +kernel

end ProphetSeparation.Calibration.Grid
