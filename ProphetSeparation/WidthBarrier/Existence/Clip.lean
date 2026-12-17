module

public import ProphetSeparation.WidthBarrier.Existence.Normalize
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Benchmark bounds and truncation at the online value
`benchmark_above` isolates the price contribution. `benchmark_cap` bounds the total.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real
variable (g : RunningGame)

/-- Probability of at least one mark strictly above the specified level. -/
def streamTail (z : ℝ) := 1 - exp (-(g.Λ.real (Ioi z)))

theorem bench_split {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫ z in Ioi s, streamTail g z) =
    (∫ z in Ioc s t, streamTail g z) + ∫ z in Ioi t, streamTail g z := by
  have hi : IntegrableOn (streamTail g) (Ioi s) :=
    (streamBench_integrable g).mono_set (Ioi_subset_Ioi hs)
  rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi ht))]

/-- When all marks exceed the sure price, it contributes only on an empty stream. -/
theorem benchmark_above (ha : ∀ᵐ c ∂g.Λ, g.a < c) :
    g.benchmark = streamBench g + g.a * exp (-g.rate) := by
  have hb : (∫ z in Ioc 0 g.a, streamTail g z) = g.a * (1 - exp (-g.rate)) := by
    have he (z) (hz : z ∈ Ioc 0 g.a) : streamTail g z = 1 - exp (-g.rate) := by
      have hμ : g.Λ (Ioi z) = g.Λ univ := measure_congr
        (ha.mono fun c hc ↦ ⟨fun _ ↦ mem_univ _, fun _ ↦ hz.2.trans_lt hc⟩)
      simp [streamTail, RunningGame.rate, Measure.real, hμ]
    rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_const,
      volume_real_Ioc, sub_zero, max_eq_left g.price, smul_eq_mul]
  change g.d + g.a + (∫ z in Ioi g.a, streamTail g z) =
    g.d + (∫ z in Ioi 0, streamTail g z) + _
  rw [bench_split g le_rfl g.price, hb]
  ring

theorem benchmark_bounded (ha : g.a ≤ 1) (hc : ∀ᵐ c ∂g.Λ, c ≤ 1) :
    g.benchmark = g.d + g.a + ∫ z in Ioc g.a 1, streamTail g z := by
  change g.d + g.a + (∫ z in Ioi g.a, streamTail g z) = _
  have hz (z) (hz : z ∈ Ioi (1:ℝ)) : streamTail g z = 0 := by
    have hμ : g.Λ (Ioi z) = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (hc.mono fun _ h ↦ not_lt.mpr (h.trans hz.le))
    simp [streamTail, Measure.real, hμ]
  rw [bench_split g g.price ha, setIntegral_congr_fun measurableSet_Ioi hz]
  simp

/-- With prices and marks bounded by one, only drift can add to that bound. -/
theorem benchmark_cap (ha : g.a ≤ 1) (hc : ∀ᵐ c ∂g.Λ, c ≤ 1) :
    g.benchmark ≤ g.d + 1 := by
  have ht : (∫ z in Ioc g.a 1, streamTail g z) ≤ ∫ _ in Ioc g.a (1:ℝ), (1:ℝ) :=
    integral_mono (g.benchmark_integrable.mono_set Ioc_subset_Ioi_self)
      (integrable_const _) (fun z ↦ sub_le_self _ (exp_pos _).le)
  rw [setIntegral_const, volume_real_Ioc, max_eq_left (sub_nonneg.mpr ha), smul_eq_mul] at ht
  rw [benchmark_bounded g ha hc]
  linarith

end ProphetSeparation.WidthBarrier
