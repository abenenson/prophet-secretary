module

public import ProphetSeparation.WidthBarrier.Existence.Continuity
public import ProphetSeparation.WidthBarrier.Existence.Benchmark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Attainment under a temporary cap on the rate

`capped_optimum` maximizes the benchmark on the closed online-value-one
slice. Deleting dominated marks preserves the optimizer by comparison.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real
namespace Capped

variable {M : ℝ}

/-- Every admissible ratio has a representative on the compact slice
with at least the reciprocal benchmark. -/
theorem normalize (hM : 0 < M) (g : RunningGame) (hr : g.rate ≤ M) (hb : 0 < g.benchmark) :
    ∃ p : Box, (decode M p).online = 1 ∧ g.benchmark / g.online ≤ (decode M p).benchmark := by
  have h := online_pos g hb
  have hk := inv_pos.mpr h
  let f := scaleGame g hk
  have ho : f.online = 1 := (scale_online g hk).trans (inv_mul_cancel₀ h.ne')
  have h1 := clipped_online f ho
  have h2 : (clipped f).rate ≤ M := by rw [clipped_rate, scale_rate]; exact hr
  obtain ⟨p,hp⟩ := represent M hM (clipped f) h2
    ((sure_le_online _).trans_eq h1) ((drift_le_online _).trans_eq h1) (clipped_marks f)
  refine ⟨p, hp.symm ▸ h1, ?_⟩
  rw [hp, div_eq_inv_mul]
  exact (scale_benchmark g hk).symm.le.trans
    (clipped_benchmark f ((sure_le_online _).trans_eq ho))

/-- A normalized maximizer in the compact parameter space compares against
all games under the same rate cap, including unbounded mark distributions. -/
theorem maximize (hM : 0 < M) :
    ∃ g : RunningGame, g.rate ≤ M ∧ g.online = 1 ∧ 0 < g.benchmark ∧
      (∀ᵐ c ∂g.Λ, c ≤ 1) ∧
      ∀ f : RunningGame, f.rate ≤ M → 0 < f.benchmark →
        g.online / g.benchmark ≤ f.online / f.benchmark := by
  let s := {q : Box | (decode M q).online = 1}
  have hs : IsCompact s :=
    (isClosed_eq (online_cont M hM.le) continuous_const).isCompact
  let u : RunningGame := ⟨1,0,0,zero_le_one,le_rfl,inferInstance,by simp,by simp⟩
  have hb : 0 < u.benchmark := by simp [RunningGame.benchmark, u]
  have hr : u.rate ≤ M := by simpa [RunningGame.rate, u] using hM.le
  obtain ⟨q,hq,hq'⟩ := normalize hM u hr hb
  obtain ⟨p,hp,hmax⟩ := hs.exists_isMaxOn ⟨q,hq⟩ (benchmark_cont M).continuousOn
  have hpos : 0 < (decode M p).benchmark :=
    (div_pos hb (online_pos u hb)).trans_le (hq'.trans (hmax hq))
  refine ⟨decode M p, rate M p hM.le, hp, hpos, marks M p, ?_⟩
  intro f hf hfb
  obtain ⟨r,hr',hbound⟩ := normalize hM f hf hfb
  have hle := (div_le_iff₀ (online_pos f hfb)).mp
    (hbound.trans (show _ ≤ (decode M p).benchmark from hmax hr'))
  rw [div_le_div_iff₀ hpos hfb, show (decode M p).online = 1 from hp, one_mul, mul_comm]
  exact hle

end Capped

/-- A minimizing game exists at every positive rate cap. It is normalized to
online value one and all its marks lie strictly above the sure price. -/
theorem capped_optimum (M : ℝ) (hM : 0 < M) :
    ∃ g : RunningGame, g.rate ≤ M ∧ g.online = 1 ∧ 0 < g.benchmark ∧
      (∀ᵐ c ∂g.Λ, g.a < c ∧ c ≤ 1) ∧
      ∀ f : RunningGame, f.rate ≤ M → 0 < f.benchmark →
        g.online / g.benchmark ≤ f.online / f.benchmark := by
  obtain ⟨g,hr,ho,hb,hc,hmin⟩ := Capped.maximize hM
  have htr := (trimmed_rate g).trans hr
  have htb : 0 < (trimmed g).benchmark := (trimmed_benchmark g).symm ▸ hb
  have hle := hmin (trimmed g) htr htb
  rw [trimmed_benchmark, div_le_div_iff_of_pos_right hb] at hle
  have he := le_antisymm (trimmed_online g) hle
  refine ⟨trimmed g, htr, he.trans ho, htb, ?_, ?_⟩
  · exact (ae_restrict_mem measurableSet_Ioi).and (ae_restrict_of_ae hc)
  rw [he, trimmed_benchmark]
  exact hmin

end ProphetSeparation.WidthBarrier
