module

public import ProphetSeparation.WidthBarrier.Existence.Response

/-!
# Benchmark response to changing the stream

A mark above the sure price adds the integrated probability of having
no larger mark between the two prices.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier.Variation
open Real MeasureTheory Set Filter Topology

def priceGain (g : RunningGame) (c : ℝ) := ∫ z in g.a..c, Real.exp (-(g.Λ.real (Ioi z)))

/-- Directional derivative along the same sequence as the online variation. -/
def Move.benchLim {g : RunningGame} (m : Move g) (l : ℝ) : Prop :=
  Tendsto (fun n ↦ ((m.game n).benchmark - g.benchmark) / m.step n) atTop (𝓝 l)

end ProphetSeparation.WidthBarrier.Variation
