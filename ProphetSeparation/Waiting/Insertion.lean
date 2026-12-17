module

public import ProphetSeparation.Waiting.Posterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Inserting one more label

Consider the same rule always passing on the inserted label. Its income
is unchanged, so the entire increase in the optimal value goes into
its regret. The regret on that label alone controls the insertion cost.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date
open Window (total stock_pos)

variable (a : Rule n) (U : Finset (Fin n)) (j : Fin n)

/-- The value of adding the possibility that label `j` is still pending. -/
def premium (t : ℝ) :=
  (1-t) * stock I a U t * (price I d a U {j} t - live I d a U t)

/-- Ignore all offers at a single label. -/
def omitLabel : Rule n where
  accept i x t := if i = j then 0 else a.accept i x t
  bounds i x t := by split; · exact ⟨le_rfl, zero_le_one⟩
                     · exact a.bounds i x t
  measurable i x := by
    by_cases h : i = j
    · simp [h]
    · simpa [h] using a.measurable i x
  right i x t := by
    by_cases h : i = j
    · simp [h, continuousWithinAt_const]
    · simpa [h] using a.right i x t

/-- Loss density from always passing on the added label. -/
def insertCost (x t : ℝ) := penalty I d (omitLabel a j) U j x t

variable {U j} {t : ℝ}

theorem stock_omit (hj : j ∉ U) (t : ℝ) :
    stock I (omitLabel a j) U t = stock I a U t := by
  refine prod_congr rfl fun i hi ↦ ?_
  simp [survive, omitLabel, ne_of_mem_of_not_mem hi hj]

theorem total_omit (hj : j ∉ U) (f : Finset (Fin n) → ℝ) (t : ℝ) :
    total I (omitLabel a j) U f t = total I a U f t := by
  refine sum_congr rfl fun S _ ↦ congrArg (· * f S) (congrArg ((1-t)^S.card * ·) ?_)
  refine prod_congr rfl fun i hi ↦ ?_
  simp [gone, pass, omitLabel, ne_of_mem_of_not_mem (mem_sdiff.mp hi).1 hj]

theorem stock_omit_insert (hj : j ∉ U) (t : ℝ) :
    stock I (omitLabel a j) (insert j U) t = stock I a U t := by
  rw [stock, prod_insert hj, ← stock, stock_omit I a hj]
  simp [survive, omitLabel, mean_const]

theorem income_omit (hj : j ∉ U) (t : ℝ) :
    income I d (omitLabel a j) (insert j U) t = income I d a U t := by
  rw [income, income, stock_omit_insert I a hj, density, sum_insert hj,
    show Date.price I (omitLabel a j) j t = 0 by simp [Date.price, omitLabel, mean_const],
    zero_mul, zero_add, density]
  refine congrArg (· + _) (sum_congr rfl fun i hi ↦ ?_)
  have hn := ne_of_mem_of_not_mem hi hj
  rw [erase_insert_of_ne hn.symm, stock_omit_insert I a (notMem_mono (erase_subset i U) hj)]
  simp [Date.price, omitLabel, hn]

theorem gap_omit_insert (hj : j ∉ U) (ht : t ∈ Ico (0 : ℝ) 1) :
    gap I d (omitLabel a j) (insert j U) t = premium I d a U j t + gap I d a U t := by
  have hg : gone I (omitLabel a j) j t = t := by
    simp [gone, pass, omitLabel, mean_const]
  rw [gap, gap, tailPay, tailPay, optTotal, Window.total_insert I (omitLabel a j) hj,
    total_omit I a hj, total_omit I a hj, hg, live_eq I d a U ht, Window.total_live I a U _ ht,
    Window.total_live I a U _ ht, premium, price]
  simp only [income_omit I d a hj, union_singleton, live]
  ring

theorem insertCost_pass (hj : j ∉ U) (x : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    stock I a U t * (x-live I d a U t) ≤ insertCost I d a U j x t := by
  have h := penalty_pass I d (omitLabel a j) U j x ht
  rw [show (omitLabel a j).accept j x t = 0 by simp [omitLabel],
    sub_zero, one_mul, live, Window.liveMean, total_omit I a hj, stock_omit I a hj] at h
  exact h

theorem insertion (hj : j ∉ U) (ht : t ∈ Ico (0 : ℝ) 1) {s : ℝ} (hs : t ≤ s) (hs' : s ≤ 1) :
    (I j).mean (fun x ↦ ∫ u in s..1, insertCost I d a U j x u) ≤
      premium I d a U j t + gap I d a U t := by
  rw [← gap_omit_insert I d a hj ht]
  refine le_trans ?_ (gap_mono I d (omitLabel a j) _ (Set.Ico_subset_Icc_self ht)
    ⟨ht.1.trans hs, hs'⟩ hs)
  unfold insertCost
  rw [gap_eq I d _ _ hs', ← mean_integral _ _ (fun x _ ↦ reg_penalty I d (omitLabel a j) U j x)]
  refine intervalIntegral.integral_mono_on hs'
    ((reg_mean (I j) fun x _ ↦ reg_penalty I d (omitLabel a j) U j x).int _ _)
    ((reg_loss I d _ _).int _ _) fun u hu ↦ ?_
  rw [loss, sum_insert hj, erase_insert hj]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ mean_nn _ fun x _ ↦
    penalty_nn I d _ _ i x ⟨ht.1.trans (hs.trans hu.1), hu.2⟩)

end ProphetSeparation.Wait
