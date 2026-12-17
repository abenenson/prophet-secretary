module

public import ProphetSeparation.OneFlag.Flag
public import ProphetSeparation.OneFlag.Table
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# A finite comparison between online rules

On this instance, every first-eligible rule and mixture earns less than
0.889471 times the reward of the one-flag policy. Both sides are online
payoffs. No prophet normalization is used.
-/

public noncomputable section

namespace ProphetSeparation.OneFlag

open MeasureTheory

/-- There is uniform slack between the payment ceiling and the target. -/
theorem margin : phiP * (1214784 / 1000000) < 889471 / 1000000 * reward phiGame flag := by
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left flag_lower (by norm_num))
  norm_num [phiP]

/-- On this instance every first-eligible rule earns less than 0.889471
times the one-flag policy's expected reward. -/
theorem strict (e : FirstEligible 32768) :
    reward phiGame (first e) < 889471 / 1000000 * reward phiGame flag :=
  (payment e).trans_lt margin

/-- An independent seed may fix the entire table arbitrarily. As usual
the Bochner integral is zero if the integrand is nonintegrable. -/
theorem mixture_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → FirstEligible 32768) :
    (∫ ω, reward phiGame (first (e ω)) ∂μ) ≤ phiP * (1214784 / 1000000) := by
  by_cases h : Integrable (fun ω ↦ reward phiGame (first (e ω))) μ
  · simpa using integral_mono h (integrable_const (phiP * (1214784 / 1000000)))
      (fun ω ↦ payment (e ω))
  · rw [integral_undef h]
    exact mul_nonneg p_pos.le (by norm_num)

/-- On this instance every mixture of first-eligible rules earns less
than 0.889471 times the one-flag policy's expected reward. -/
theorem mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → FirstEligible 32768) :
    (∫ ω, reward phiGame (first (e ω)) ∂μ) < 889471 / 1000000 * reward phiGame flag :=
  (mixture_le μ e).trans_lt margin

/-- Include all pure tables and all independently randomized tables on
probability spaces with `Ω : Type`. This restriction on the set used for
the supremum loses nothing for the bound. The same payment ceiling holds
for seed spaces in every universe by `mixture_le`. -/
def payments : Set ℝ :=
  Set.range (fun e : FirstEligible 32768 ↦ reward phiGame (first e)) ∪
    {x | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (e : Ω → FirstEligible 32768), x = ∫ ω, reward phiGame (first (e ω)) ∂μ}

theorem sSup_payments_le : sSup payments ≤ phiP * (1214784 / 1000000) := by
  have hn : payments.Nonempty :=
    ⟨_, Or.inl ⟨(fun _ _ _ ↦ false : FirstEligible 32768), rfl⟩⟩
  refine csSup_le hn fun x hx ↦ ?_
  rcases hx with ⟨e, rfl⟩ | ⟨Ω, m, μ, hμ, e, rfl⟩
  · exact payment e
  · exact mixture_le μ e

theorem sup_lt_flag : sSup payments < 889471 / 1000000 * reward phiGame flag :=
  sSup_payments_le.trans_lt margin

theorem online_pos : 0 < online phiGame :=
  flag_pos.trans_le (reward_le_online phiGame flag)

/-- The single-instance separation remains strict after taking the supremum. -/
theorem sup_lt_online : sSup payments < 889471 / 1000000 * online phiGame :=
  sup_lt_flag.trans_le (mul_le_mul_of_nonneg_left (reward_le_online phiGame flag) (by norm_num))

theorem sup_ratio : sSup payments / online phiGame < 889471 / 1000000 :=
  (div_lt_iff₀ online_pos).mpr sup_lt_online

end ProphetSeparation.OneFlag
