module

public import ProphetSeparation.WindowStrong.Right
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The contradiction in the waiting game

Sum the two-history estimate only over retained types, using the
full regret as an upper bound. The selected seed's fifth-power
budget is strictly too small.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n)


open Date Wait

variable {I} {d F m : ℝ} {a : Rule n} {w : Selector n} {μ : Mix (Rule n)} {j : Fin n}

theorem retained_charge (ht : WaitTight I d margin) (hc : Credits I d w μ)
    (ha : Seed I d a F) (hm : Core I w j m) {i : Fin n} (hi : j ≠ i) (x : ℝ) :
    coeff m * F^5 * m^2 * (choiceProb I w i x * kept I w d μ m i x) ≤
      1.446 * charge I d a i x := by
  have hn := charge_nn I d a i x
  rw [kept]
  split
  · rename_i hb
    rw [middle]
    split
    · rename_i hx
      rw [mul_one]
      exact Offer.charge_lower ⟨I, d, w, μ, a, F, j, m, i, x, ht, hc, ha, hm,
        hi, hx.1, hx.2, hb⟩
    rw [mul_zero, mul_zero]
    exact mul_nonneg (by norm_num) hn
  rw [mul_zero, mul_zero]
  exact mul_nonneg (by norm_num) hn

theorem retained_total (ht : WaitTight I d margin) (hc : Credits I d w μ)
    (ha : Seed I d a F) (hm : Core I w j m) :
    coeff m * F^5 * m^2 * off I w j (kept I w d μ m) ≤ 1.446 * regret I d a := by
  rw [off, ← sum_charge, ← add_sum_erase _ _ (mem_univ j), mul_add]
  refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num)
    (mean_nn _ fun v _ ↦ charge_nn I d a j v)) ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← Window.mean_mul, ← Window.mean_mul]
  exact mean_mono (I i) fun x _ ↦ retained_charge ht hc ha hm (mem_erase.mp hi).1.symm x

/-- The normalized waiting-game contradiction hypothesis is impossible
at margin `10⁻¹¹`. -/
theorem no_tight (hn : 0 < n) (I : Instance n) (d : ℝ) :
    ¬ WaitTight I d (1 / 10^11) := by
  intro ht
  obtain ⟨w, hw⟩ := Window.ranked_exists hn
  obtain ⟨μ, hc⟩ := getCredits I d w hn ht (Window.ranked_optimal I hw)
  obtain ⟨a, F, ha⟩ := hc.seed
  obtain ⟨j, m, hm⟩ := core_exists hn ht hw
  have hl := mul_lt_mul_of_pos_right (hm.cover hw hc ht) (pow_pos ha.pos 5)
  linarith only [hl, retained_total ht hc ha hm, ha.cost]

/-- No finite-support instance with prophet value one and at least one offer
has adaptive value at most `c_first + 10⁻¹¹`. -/
theorem no_tight_finite (hn : 0 < n) (I : Instance n) :
    ¬ TightAt I (1 / 10^11) := by
  intro ht
  obtain ⟨J, d, h⟩ := toWait I hn le_rfl ht
  exact no_tight hn J d h

end ProphetSeparation.WindowStrong
