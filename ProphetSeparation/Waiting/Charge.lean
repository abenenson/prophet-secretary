module

public import ProphetSeparation.Waiting.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Omission and typewise regret

A missing label contributes a factor equal to its past rejection mass.
`gap_two` uses this twice. `sum_charge` partitions regret across labels
and types, and `fork` compares both histories at a common action.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date
open Window (total total_insert mean_cost cost_pass cost_take liveMean)

variable (a : Rule n) (U : Finset (Fin n)) (i : Fin n) (v : ℝ) {t : ℝ}

/-- Integrated regret conditional on one offer. -/
def charge := ∫ u in (0 : ℝ)..1, penalty I d a (univ.erase i) i v u

/-- Posterior price given survival of `U` and the guaranteed presence of `K`. -/
def price (K : Finset (Fin n)) (t : ℝ) :=
  liveMean I a U (fun S ↦ val I d (S ∪ K) (1-t)) t

/-- Posterior price with no additional labels forced pending. -/
def live (t : ℝ) := liveMean I a U (fun S ↦ val I d S (1-t)) t


theorem price_empty (t : ℝ) : price I d a U ∅ t = live I d a U t := by
  simp [price, live]

theorem live_eq (ht : t ∈ Ico (0 : ℝ) 1) :
    optTotal I d a U t = stock I a U t * live I d a U t := by
  exact Window.total_live I a U _ ht

theorem charge_nn : 0 ≤ charge I d a i v := by
  exact intervalIntegral.integral_nonneg zero_le_one fun _ ht ↦ penalty_nn I d a _ i v ht

theorem sum_charge : ∑ j, (I j).mean (charge I d a j) = regret I d a := by
  rw [regret_eq]
  unfold loss
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦
    (reg_mean (I j) fun v _ ↦ reg_penalty I d a (univ.erase j) j v).int _ _)]
  exact sum_congr rfl fun j _ ↦
    (mean_integral _ _ (fun v _ ↦ reg_penalty I d a (univ.erase j) j v) _ _).symm

theorem label_charge : (I i).mean (charge I d a i) ≤ regret I d a := by
  rw [← sum_charge]
  exact single_le_sum (f := fun j ↦ (I j).mean (charge I d a j))
    (fun j _ ↦ mean_nn _ fun u _ ↦ charge_nn I d a j u) (mem_univ i)

theorem charge_lower {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (∫ t in l..r, penalty I d a (univ.erase i) i v t) ≤ charge I d a i v := by
  exact intervalIntegral.integral_mono_interval hl hlr hr
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      penalty_nn I d a _ i v (Set.Ioc_subset_Icc_self ht))
    ((reg_penalty I d a _ i v).int _ _)

theorem charge_interval {l r c : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (h : ∀ t ∈ Icc l r, c ≤ penalty I d a (univ.erase i) i v t) :
    (r-l) * c ≤ charge I d a i v := by
  have he := intervalIntegral.integral_mono_on hlr (intervalIntegrable_const (c := c))
    ((reg_penalty I d a _ i v).int _ _) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  exact he.trans (charge_lower I d a i v hl hlr hr)

theorem penalty_pass (ht : t ∈ Ico (0 : ℝ) 1) :
    stock I a U t * ((1-a.accept i v t) * (v-live I d a U t)) ≤
      penalty I d a U i v t := by
  exact (mul_le_mul_of_nonneg_left (cost_pass _ _ _) (Window.stock_pos I a U ht).le).trans
    (mean_cost I a U v (fun S ↦ val I d S (1-t)) (a.accept i v t) ht)

theorem penalty_take (ht : t ∈ Ico (0 : ℝ) 1) :
    stock I a U t * (a.accept i v t * (live I d a U t-v)) ≤
      penalty I d a U i v t := by
  exact (mul_le_mul_of_nonneg_left (cost_take _ _ _) (Window.stock_pos I a U ht).le).trans
    (mean_cost I a U v (fun S ↦ val I d S (1-t)) (a.accept i v t) ht)

/-- Both histories must use the same decision at the arrival. -/
theorem fork {j : Fin n} (hj : j ∉ U) (ht : t ∈ Ico (0 : ℝ) 1) :
    gone I a j t * (stock I a U t * ((1-a.accept i v t) * (v-live I d a U t))) +
    (1-t) * (stock I a U t * (a.accept i v t * (price I d a U {j} t-v))) ≤
      penalty I d a (insert j U) i v t := by
  rw [penalty, total_insert I a hj]
  refine add_le_add
    (mul_le_mul_of_nonneg_left (penalty_pass I d a U i v ht) (gone_mem I a j ht.1).1)
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2.le))
  simp only [price, union_singleton]
  exact (mul_le_mul_of_nonneg_left (cost_take _ _ _) (Window.stock_pos I a U ht).le).trans
    (mean_cost I a U v (fun S ↦ val I d (insert j S) (1-t)) (a.accept i v t) ht)

variable {U} {j : Fin n}

theorem loss_insert (hj : j ∉ U) (ht : t ∈ Icc (0 : ℝ) 1) :
    gone I a j t * loss I d a U t ≤ loss I d a (insert j U) t := by
  rw [loss, loss, sum_insert hj, mul_sum]
  refine le_add_of_nonneg_of_le (mean_nn _ fun x _ ↦ penalty_nn I d a _ j x ht)
    (sum_le_sum fun k hk ↦ ?_)
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem hk hj).symm, ← Window.mean_mul]
  refine mean_mono _ fun x _ ↦ ?_
  rw [penalty, penalty, total_insert I a (notMem_mono (erase_subset k U) hj)]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht.2)
    (Window.total_nn I a _ _ ht fun _ _ ↦ Window.cost_nn _ _ (a.bounds k x _)))

theorem gap_insert (hj : j ∉ U) (ht : t ∈ Icc (0 : ℝ) 1) :
    gone I a j t * gap I d a U t ≤ gap I d a (insert j U) t := by
  rw [gap_eq I d a _ ht.2, gap_eq I d a _ ht.2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht.2
    (((reg_loss I d a U).int _ _).const_mul _) ((reg_loss I d a _).int _ _) fun u hu ↦ ?_
  have h : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hu.1, hu.2⟩
  exact (mul_le_mul_of_nonneg_right (sub_nonneg.mp (gone_diff I a j hu.1).1)
    (loss_nn I d a U h)).trans (loss_insert I d a hj h)

theorem gap_erase (hj : j ∈ U) (ht : t ∈ Icc (0 : ℝ) 1) :
    gone I a j t * gap I d a (U.erase j) t ≤ gap I d a U t := by
  simpa only [insert_erase hj] using gap_insert I d a (notMem_erase j U) ht

theorem gap_one (ht : t ∈ Icc (0 : ℝ) 1) :
    gone I a i t * gap I d a (univ.erase i) t ≤ regret I d a := by
  exact (gap_erase I d a (mem_univ i) ht).trans (gap_le I d a ht)

theorem gap_two (hji : j ≠ i) (ht : t ∈ Icc (0 : ℝ) 1) :
    gone I a i t * gone I a j t * gap I d a ((univ.erase i).erase j) t ≤ regret I d a := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (gap_erase I d a (mem_erase.mpr ⟨hji, mem_univ j⟩) ht)
    (gone_mem I a i ht.1).1).trans (gap_one I d a i ht)

/-- Pay for omission of any specified group using their joint past rejection mass. -/
theorem gap_omit (K : Finset (Fin n)) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∏ j ∈ K, gone I a j t) * gap I d a (univ \ K) t ≤ regret I d a := by
  induction K using Finset.induction_on with
  | empty => simpa using gap_le I d a ht
  | @insert j K hj ih =>
    have h : j ∈ (univ : Finset (Fin n)) \ K := by simp [hj]
    rw [prod_insert hj, mul_comm (gone I a j t), mul_assoc,
      show (univ : Finset (Fin n)) \ insert j K = (univ \ K).erase j by ext; simp]
    exact (mul_le_mul_of_nonneg_left (gap_erase I d a h ht)
      (prod_nonneg fun k _ ↦ (gone_mem I a k ht.1).1)).trans ih

end ProphetSeparation.Wait
