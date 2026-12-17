module

public import ProphetSeparation.Calibration.Result
public import ProphetSeparation.Guarantees
public import ProphetSeparation.Dyadic
public import ProphetSeparation.Embedding
public import ProphetSeparation.General
public import ProphetSeparation.Crossing
public import ProphetSeparation.Weighted
public import ProphetSeparation.Elapsed
public import ProphetSeparation.Trapezoid
public import ProphetSeparation.Interpolation
public import ProphetSeparation.Shape
public import ProphetSeparation.Chain
public import ProphetSeparation.Pointwise
public import ProphetSeparation.Balance
public import ProphetSeparation.FixedPoint
public import ProphetSeparation.Soundness
public import ProphetSeparation.Flow
public import ProphetSeparation.OneFlag.Result
public import ProphetSeparation.Flags.Result
public import ProphetSeparation.SignCert
public import ProphetSeparation.Online.Result
public import ProphetSeparation.Online.Phase.Result
public import ProphetSeparation.Online.Direct.Result
public import ProphetSeparation.Online.TwoAverage
public import ProphetSeparation.PolyMemory.Seeded
public import ProphetSeparation.WidthBarrier.First
public import ProphetSeparation.WidthBarrier.Dichotomy
public import ProphetSeparation.WidthBarrier.Existence.Result
public import ProphetSeparation.Bellman
public import ProphetSeparation.Winner
public import ProphetSeparation.Upper.Ceiling
public import ProphetSeparation.Barrier.Result
public import ProphetSeparation.Sharp.Result
public import ProphetSeparation.Conflict.Result
public import ProphetSeparation.Date.Padding
public import ProphetSeparation.Date.Thinning
public import ProphetSeparation.Window.Separation
public import ProphetSeparation.Window.Early
public import ProphetSeparation.WindowStrong.Result

/-!
# Full-information prophet secretary

Import `ProphetSeparation.Model` for the finite game alone. Its `Instance`,
`FirstEligible` and `Policy` describe the laws and the two policy classes.
Compare `reward` with `online` and `prophet`. For general laws, start with
`ProphetSeparation.General`. All names below are relative to `ProphetSeparation`.

* **First-eligible guarantee.** `First` defines `c_first`. Calibration gives
  `c_first_ge_720`. The finite date witness in `Sharp.Result` and the padding
  argument in `Date.Padding` give `c_first_lt_sharp`.
* **Uniform separation.** `WindowStrong.Result` proves
  `c_first_add_mul_prophet_le_online` on finite supports and
  `General.c_first_add_mul_prophet_le_online` for general laws.
  The worst-case comparison is `c_first_add_le_c_adaptive`.
* **One fixed instance.** On the eight-price game, `Barrier.Result` bounds
  first-eligible mixtures by `first_eligible_barrier_mixture`.
  `Conflict.Result` supplies `adaptive_lower` and `conflict_mixture`.
* **Adaptive constants.** `Dyadic` proves `c_adaptive_eq_c_finite`.
  Use `c_adaptive_ge_720` and `c_adaptive_lt` for the two bounds.
  `Upper.Ceiling` gives `poisson_ceiling` for `c_poisson`.
-/
