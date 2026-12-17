module

public import ProphetSeparation.Calibration.MassTest

/-!
# Residual upper bounds at the 33 mass knots
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Mass

open Grid

/-- Packed residual bounds, scaled by a billion. -/
def heights (i : Nat) : Nat :=
  digit 32 (pack 320 [
    0x1b0ebecc1e0978542121133724602ebb27d8ca0e2b794e1a2f4603d5333ebaea375e4d853b9aca00,
    0x77038e408b0b9b10a1229530b980f260d42efb50f17e7431118ccb0134797a515ab9aef18423abb,
    0x6e2d3700bc991d01204ac301997bf70228774b02ce06460389e2e9045d9c80054973c9064e58c9,
    0x1312d0003499a6]) i

end ProphetSeparation.Calibration.Mass
