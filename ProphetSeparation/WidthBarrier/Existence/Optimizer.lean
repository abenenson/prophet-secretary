module

public import ProphetSeparation.WidthBarrier.Existence.Gain
public import ProphetSeparation.SignCert.Statement

/-!
# A normalized optimizer before stream variations

The sure price has a crossing on the stream-only path. Its constraints are
recorded independently of any conclusions on the atoms of the mark law.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real

/-- A global optimizer with gain one at zero and bounded marks above the sure price. -/
structure Optimum where
  g : RunningGame
  A : ℝ
  cap : ℝ
  bench_pos : 0 < g.benchmark
  minimizes : g.online = c_running * g.benchmark
  drift_pos : 0 < g.d
  sure_le : g.a ≤ cap
  marks_le : ∀ᵐ c ∂g.Λ, c ≤ cap
  above : ∀ᵐ c ∂g.Λ, g.a < c
  norm : streamGain g 0 = 1
  mass : g.rate ∈ Ioc (0:ℝ) (7/2)
  sure : A ∈ Ioc (0:ℝ) (724/1000)
  crossing : g.X A = g.a
  price : g.a = SignCert.F g.rate A
  upper : 1000*SignCert.F g.rate A ≤ 724*SignCert.E g.rate A
  lower : 38*SignCert.F g.rate 1 ≤ 1000*SignCert.F g.rate A*SignCert.E g.rate 1

end ProphetSeparation.WidthBarrier
