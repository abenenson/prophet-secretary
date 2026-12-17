module

public import ProphetSeparation.WidthBarrier.Existence.Crossings
import ProphetSeparation.WidthBarrier.Existence.Stationarity
import ProphetSeparation.WidthBarrier.Existence.Slopes
import Mathlib.Tactic.Ring

/-!
# The bottom of the stream support

At the least support price the whole stream is strictly above the price
almost surely. The two contact equations therefore use the full rate.
Their first equation forces a crossing of the pending path before time one.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Real Set Variation
open scoped Topology

namespace Bottom
private theorem least (o : Optimum) [NoAtoms o.g.Λ]
    (hs : ∀ c ∈ o.g.Λ.support, o.g.a < c) :
    ∃ v ∈ o.g.Λ.support, (∀ᵐ c ∂o.g.Λ, v < c) ∧
      ∀ ε : ℝ, 0 < ε → 0 < o.g.Λ (Icc v (v+ε)) := by
  have hz : o.g.Λ ≠ 0 := by
    intro h
    simpa [RunningGame.rate, h] using o.mass.1
  have hb : BddBelow o.g.Λ.support := ⟨o.g.a, fun c hc ↦ (hs c hc).le⟩
  let v := sInf o.g.Λ.support
  have hv : v ∈ o.g.Λ.support :=
    Measure.isClosed_support.csInf_mem (Measure.nonempty_support hz) hb
  have hl : ∀ᵐ c ∂o.g.Λ, v ≤ c := by
    filter_upwards [Measure.support_mem_ae (μ := o.g.Λ)] with c hc
    exact csInf_le hb hc
  let := singleton_null o.g.Λ
  refine ⟨v, hv, ?_, ?_⟩
  · filter_upwards [hl, Measure.ae_ne o.g.Λ v] with c hc hn
    exact lt_of_le_of_ne hc (Ne.symm hn)
  intro ε hε
  have hp := (Measure.mem_support_iff_forall v).mp hv (Iio (v+ε))
    (Iio_mem_nhds (lt_add_of_pos_right v hε))
  refine hp.trans_le (measure_mono_ae ?_)
  filter_upwards [hl] with c hc h
  exact ⟨hc, (mem_Iio.mp h).le⟩

private theorem tail (g : RunningGame) {v : ℝ} (hm : ∀ᵐ c ∂g.Λ, v < c)
    {x : ℝ} (hx : x ≤ v) : g.Λ.real (Ioi x) = g.rate := by
  have he : g.Λ (Ioi x) = g.Λ univ := measure_congr (by
    filter_upwards [hm] with c hc
    exact ⟨fun _ ↦ mem_univ _,fun _ ↦ hx.trans_lt hc⟩)
  rw [Measure.real, he]; rfl

private theorem gain (g : RunningGame) {v : ℝ} (hv : g.a < v)
    (hm : ∀ᵐ c ∂g.Λ, v < c) :
    priceGain g v = (v - g.a) * SignCert.E g.rate 1 := by
  unfold priceGain
  refine (intervalIntegral.integral_congr (g := fun _ ↦ exp (-g.rate)) ?_).trans ?_
  · intro x hx
    rw [uIcc_of_le hv.le] at hx
    simp only [tail g hm hx.2]
  simp [intervalIntegral.integral_const, smul_eq_mul, SignCert.E]

private theorem crossing (o : Optimum) {v : ℝ} (hv : o.g.a < v)
    (hρ : 0 < c_running) (h₁ : score o.g (fun _ ↦ 1) = c_running)
    (hc : chance o.g v = c_running * exp (-o.g.rate)) :
    ∃ B ∈ Ioc (0:ℝ) 1, o.g.Y B = v := by
  have h : v < o.g.Y 1 := by
    by_contra! hh
    have ht := mul_lt_of_lt_one_right hρ (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr o.mass.1))
    rw [chance_full o.g o.drift_pos hh, h₁] at hc
    exact ht.ne hc.symm
  obtain ⟨B,hB,hy⟩ := intermediate_value_Ioo zero_le_one o.g.Y_continuous
    (show v ∈ Ioo (o.g.Y 0) (o.g.Y 1) from ⟨by simpa [RunningGame.Y] using hv, h⟩)
  exact ⟨B, ⟨hB.1,hB.2.le⟩, hy⟩

end Bottom

/-- The optimizer admits the sign geometry at its least support price.
Every positive right interval there supplies a slice of the same game. -/
theorem bottom_geometry (o : Optimum) :
    ∃ (M : Minimizer) (B : ℝ), RowGeometry M.g o.A B ∧
      ∀ ε : ℝ, 0 < ε → 0 < M.g.Λ (Icc (SignCert.v M.g.rate o.A B)
        (SignCert.v M.g.rate o.A B + ε)) := by
  obtain ⟨ha,hρ,h₁,hs,hc⟩ := stationary o
  obtain ⟨v,hv,hm,hε⟩ := Bottom.least o (fun c h ↦ (hc c h).1)
  obtain ⟨hva,hl,hp⟩ := hc v hv
  rw [Bottom.tail o.g hm le_rfl] at hp
  obtain ⟨B,hB,hy⟩ := Bottom.crossing o hva hρ h₁ hp
  obtain ⟨he,hx,hal,hy',hu⟩ := o.crossings hva hm hB hy
  rw [Bottom.gain o.g hva hm] at hl
  have sl := lowerSlopes o.g
  let M : Minimizer := ⟨o.g, o.bench_pos, o.minimizes, o.drift_pos, ha, o.cap, o.sure_le,
    o.marks_le, commonSlope o.g, commonSlope_pos o.g o.drift_pos, sl.1, sl.2⟩
  subst he
  refine ⟨M,B,?_,hε⟩
  change RowGeometry o.g o.A B
  refine ⟨⟨o.mass,o.sure,hB,o.upper,o.lower⟩, o.price, hm, fun _ h ↦ X_le_Y o.g h,
    sure_iff o, hx, hal, hy', hu, hs, ?_, ?_⟩
  · rw [SignCert.E, mul_one]; exact hp
  · exact hl.trans (by ring)

end ProphetSeparation.WidthBarrier
