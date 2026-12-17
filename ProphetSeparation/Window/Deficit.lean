module

public import ProphetSeparation.Window.High
public import ProphetSeparation.Window.Risk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Price drop caused by missing high offers

For a regular seed, early triggers with appreciable high-offer mass
would spend too much of the risk bound. The remaining high-offer
mass therefore has a substantial probability of being absent.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n)

/-- Seeds with a small sum of regret and high-price risk. -/
def Good := expense I a ≤ budget

theorem good_regret (h : Good I a) : regret I a ≤ budget :=
  (le_add_of_nonneg_right (risk_nn I a)).trans h

theorem good_risk (h : Good I a) : risk I a ≤ budget :=
  (le_add_of_nonneg_left (regret_nn I a)).trans h

theorem missing_sum (U : Finset (Fin n)) (t : ℝ) :
    total I a U (fun S ↦ ∑ j ∈ U \ S, premium I j) t =
      ∑ j ∈ U, gone I a j t * stock I a (U.erase j) t * premium I j := by
  unfold total
  simp only [mul_sum]
  rw [sum_gone]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← mass_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun S hS ↦ ?_
  have hs := notMem_mono (mem_powerset.mp hS) (notMem_erase j U)
  have he : U \ S = insert j (U.erase j \ S) := by ext; simp; grind
  rw [mass, mass, he, past, past, prod_insert (by simp)]
  ring

theorem gone_or_extra (hp : 1/10^8 ≤ stock I a univ 0.0001) (j : Fin n) :
    0.00005 ≤ gone I a j 0.0001 + 10^14 * extra I a j := by
  by_cases h : 0.00005 ≤ gone I a j 0.0001
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (extra_nn I a j)))
  have hs : 2 * 0.000025 ≤ 1 - survive I a j 0.0001 := by
    rw [survive_eq]
    linarith
  have hx := extra_lower I a j (by norm_num) (by norm_num) hs
  linarith only [hp, hx, (gone_mem I a j (by norm_num : (0:ℝ) ≤ 0.0001)).1]

theorem missing_mass (U : Finset (Fin n)) (h : Good I a)
    (hp : 1/10^8 ≤ stock I a univ 0.0001) (hh : 0.1 ≤ ∑ j ∈ U, premium I j) :
    0.000004 * stock I a U 0.0001 ≤
      total I a U (fun S ↦ ∑ j ∈ U \ S, premium I j) 0.0001 := by
  have ht : (0.0001:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have he : ∑ j ∈ U, premium I j * extra I a j ≤ budget :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      fun j _ _ ↦ mul_nonneg (premium_nn I j) (extra_nn I a j)).trans (good_risk I a h)
  have hd (j) (_ : j ∈ U) :
      0.00005 * premium I j ≤ gone I a j 0.0001 * premium I j +
        10^14 * (premium I j * extra I a j) := by
    linarith only [mul_le_mul_of_nonneg_right (gone_or_extra I a hp j) (premium_nn I j)]
  have hu := sum_le_sum hd
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hu
  have hv : 0.000004 ≤ ∑ j ∈ U, gone I a j 0.0001 * premium I j := by
    unfold budget at he
    linarith only [he, hu, hh]
  rw [missing_sum]
  refine le_trans (mul_le_mul_of_nonneg_right hv (stock_nn I a U ht)) ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (stock_sub I a U (erase_subset j U) ht) (gone_mem I a j ht.1).1) (premium_nn I j)

/-- A lower bound on the amount of price that is lost once the first
ten-thousandth of the horizon has elapsed. -/
theorem deficit (ht : Tight I) (hr : ∑ j, rate I 0.04 j ≤ 4000)
    (h : Good I a) (hp : 1/10^8 ≤ stock I a univ 0.0001)
    (i : Fin n) (hh : 0.1 ≤ ∑ j ∈ univ.erase i, premium I j)
    {t : ℝ} (hl : 0.0001 ≤ t) (hu : t < 1) :
    liveMean I a (univ.erase i) (value I) t ≤ value I (univ.erase i) - 2 / 10^11 := by
  let U := univ.erase i
  have hm : (0.0001:ℝ) ∈ Set.Ico (0:ℝ) 1 := by norm_num
  refine le_trans (live_anti I a U (value I) (controlled_value I U).1 hm
    ⟨hm.1.trans hl,hu⟩ hl) ?_
  have hv (S : Finset (Fin n)) (hs : S ⊆ U) :=
    missing I (cap I ht) hr (premium_le I ht) hs (outside I ht i)
  have he := total_mono I a U (fun S ↦ 0.000005 * ∑ j ∈ U \ S, premium I j)
    (g := fun S ↦ value I U - value I S) (Set.Ico_subset_Icc_self hm) hv
  have hd : 0.000005 * total I a U (fun S ↦ ∑ j ∈ U \ S, premium I j) 0.0001 ≤
      total I a U (fun _ ↦ value I U) 0.0001 - total I a U (value I) 0.0001 := by
    simpa only [total, mul_sum, mul_left_comm (0.000005:ℝ), mul_sub, sum_sub_distrib] using he
  rw [total_const, total_live I a U (value I) hm] at hd
  change _ ≤ value I U - _
  apply le_of_mul_le_mul_left _ (stock_pos I a U hm)
  linarith only [hd, missing_mass I a U h hp hh]

end ProphetSeparation.Window
