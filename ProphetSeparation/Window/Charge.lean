module

public import ProphetSeparation.Window.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regret charged to a type

Integrate action costs separately for each value. A lower bound need
only hold on a subinterval, which can depend on the type. Conditioning
on one more label yields two costs with a common action probability.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date Clock
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (U : Finset (Fin n))
variable (i : Fin n) (v : ℝ) {t : ℝ}

/-- Conditional contribution to regret at this type. -/
def charge := ∫ u in (0 : ℝ)..1, penalty I a (univ.erase i) i v u

theorem charge_nn : 0 ≤ charge I a i v := by
  exact intervalIntegral.integral_nonneg zero_le_one fun _ ht ↦ penalty_nn I a _ i v ht

theorem sum_charge : ∑ j, (I j).mean (charge I a j) = regret I a := by
  rw [regret_eq]
  unfold loss
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦
    (reg_mean (I j) fun v _ ↦ reg_penalty I a (univ.erase j) j v).int _ _)]
  exact sum_congr rfl fun j _ ↦
    (mean_integral _ _ (fun v _ ↦ reg_penalty I a (univ.erase j) j v) _ _).symm

theorem label_charge : (I i).mean (charge I a i) ≤ regret I a := by
  rw [← sum_charge]
  exact single_le_sum (f := fun j ↦ (I j).mean (charge I a j))
    (fun j _ ↦ mean_nn _ fun u _ ↦ charge_nn I a j u) (mem_univ i)

theorem charge_lower {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (∫ t in l..r, penalty I a (univ.erase i) i v t) ≤ charge I a i v := by
  exact intervalIntegral.integral_mono_interval hl hlr hr
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      penalty_nn I a _ i v (Set.Ioc_subset_Icc_self ht))
    ((reg_penalty I a _ i v).int _ _)

theorem charge_interval {l r c : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (h : ∀ t ∈ Icc l r, c ≤ penalty I a (univ.erase i) i v t) :
    (r-l) * c ≤ charge I a i v := by
  have he := intervalIntegral.integral_mono_on hlr (intervalIntegrable_const (c := c))
    ((reg_penalty I a _ i v).int _ _) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  exact he.trans (charge_lower I a i v hl hlr hr)

theorem mean_cost (f : Finset (Fin n) → ℝ) (p : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    stock I a U t * cost v p (liveMean I a U f t) ≤
      total I a U (fun S ↦ cost v p (f S)) t := by
  have h (g : Finset (Fin n) → ℝ) (k : ℝ) (e : ∀ S, k * g S ≤ cost v p (f S)) :
      k * total I a U g t ≤ total I a U (fun S ↦ cost v p (f S)) t := by
    refine le_trans (le_of_eq ?_) (total_mono I a U (fun S ↦ k * g S)
      (Set.Ico_subset_Icc_self ht) (fun S _ ↦ e S))
    simp only [total, mul_sum, mul_left_comm k]
  rcases le_total v (liveMean I a U f t) with h₁ | h₁
  · have hh := h (fun S ↦ f S - v) p fun _ ↦ cost_take _ _ _
    have he : total I a U (fun S ↦ f S - v) t =
        total I a U f t - total I a U (fun _ ↦ v) t := by
      simp only [total, mul_sub, sum_sub_distrib]
    rw [he, total_live I a U f ht, total_const] at hh
    rw [cost, max_eq_right h₁]
    linarith
  · have hh := h (fun S ↦ v - f S) (1-p) fun _ ↦ cost_pass _ _ _
    have he : total I a U (fun S ↦ v - f S) t =
        total I a U (fun _ ↦ v) t - total I a U f t := by
      simp only [total, mul_sub, sum_sub_distrib]
    rw [he, total_live I a U f ht, total_const] at hh
    rw [cost, max_eq_left h₁]
    linarith

theorem penalty_pass (ht : t ∈ Ico (0 : ℝ) 1) :
    stock I a U t * ((1-a.accept i v t) * (v-liveMean I a U (value I) t)) ≤
      penalty I a U i v t := by
  exact (mul_le_mul_of_nonneg_left (cost_pass _ _ _) (stock_pos I a U ht).le).trans
    (mean_cost I a U v (value I) (a.accept i v t) ht)

theorem penalty_take (ht : t ∈ Ico (0 : ℝ) 1) :
    stock I a U t * (a.accept i v t * (liveMean I a U (value I) t-v)) ≤
      penalty I a U i v t := by
  exact (mul_le_mul_of_nonneg_left (cost_take _ _ _) (stock_pos I a U ht).le).trans
    (mean_cost I a U v (value I) (a.accept i v t) ht)

/-- Both histories are charged for the *same* decision at the observed type. -/
theorem fork {j : Fin n} (hj : j ∉ U) (ht : t ∈ Ico (0 : ℝ) 1) :
    gone I a j t * (stock I a U t * ((1-a.accept i v t) * (v-liveMean I a U (value I) t))) +
    (1-t) * (stock I a U t * (a.accept i v t *
      (liveMean I a U (fun S ↦ value I (insert j S)) t-v))) ≤
      penalty I a (insert j U) i v t := by
  rw [penalty, total_insert I a hj]
  refine add_le_add
    (mul_le_mul_of_nonneg_left (penalty_pass I a U i v ht) (gone_mem I a j ht.1).1)
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2.le))
  exact (mul_le_mul_of_nonneg_left (cost_take _ _ _) (stock_pos I a U ht).le).trans
    (mean_cost I a U v (fun S ↦ value I (insert j S)) (a.accept i v t) ht)

end ProphetSeparation.Window
