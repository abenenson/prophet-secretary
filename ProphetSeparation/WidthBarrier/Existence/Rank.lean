module

public import ProphetSeparation.WidthBarrier.Existence.RankTail
public import ProphetSeparation.Upper.Ceiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Transfer of the rank-stream upper bound
`running_le_poisson` passes to the limit in the shift. `running_competitor`
uses the explicit Poisson ceiling to provide a strict competitor.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real


/-- The running-game infimum is at most the rank-stream infimum. -/
theorem running_le_poisson : c_running ≤ c_poisson := by
  apply le_c_poisson
  intro R hR
  by_contra! hn
  let e := (c_running * R.benchmark - R.online) / (2*(1+R.P))
  have hp : 0 < 1 + R.P := add_pos_of_pos_of_nonneg zero_lt_one R.rate_nonneg
  have he : 0 < e := div_pos (sub_pos.mpr hn) (by positivity)
  have hb := RankTransfer.benchmark R he
  have h := (le_div_iff₀ (hb.symm ▸ add_pos hR he :
      0 < (RankTransfer.game R he).benchmark)).mp
    (c_running_le _ (by rw [hb]; exact add_pos hR he))
  rw [hb] at h
  have ho := RankTransfer.online_le R he
  have heq : e*(2*(1+R.P)) = c_running*R.benchmark - R.online :=
    div_mul_cancel₀ _ (by positivity)
  unfold RankTransfer.err at ho
  linarith [mul_nonneg c_running_nonneg he.le]

/-- Some finite-rate game beats the target used for removing the temporary rate cap. -/
theorem running_competitor :
    ∃ g : RunningGame, 0 < g.benchmark ∧ g.online / g.benchmark < 723/1000 := by
  by_contra! hn
  have hl : 723/1000 ≤ c_running := by
    apply c_running_isGLB.2
    rintro _ ⟨g,hg,rfl⟩
    exact hn g hg
  have hu := running_le_poisson.trans poisson_ceiling
  linarith

end ProphetSeparation.WidthBarrier
