module

public import ProphetSeparation.Waiting.Transport
public import ProphetSeparation.Window.Bottom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Stopping density on a subset of labels

The probability of an acceptance on an interval is the integral of this
density. Specializing to a fixed test run after a common start date will
give a uniform bound on each label's selection probability.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date
open Window (total_const mean_sub stock_sub stock_zero stock_drift drift)

variable (a : Rule n) (U : Finset (Fin n)) (i : Fin n)

/-- Probability of a trigger on the given label and date. -/
def trigger (t : ℝ) := (I i).mean fun x ↦ a.accept i x t

/-- Total stopping density on a family of labels. -/
def flow (t : ℝ) := ∑ j ∈ U, trigger I a j t * stock I a (U.erase j) t

theorem trigger_mem (t : ℝ) : trigger I a i t ∈ Icc (0 : ℝ) 1 := by
  exact ⟨mean_nn _ fun x _ ↦ (a.bounds i x t).1,
    (mean_mono _ (g := fun _ ↦ 1) fun x _ ↦ (a.bounds i x t).2).trans_eq (mean_const _ _)⟩

theorem reg_label : Regular (fun t ↦ trigger I a i t * stock I a (U.erase i) t) :=
  (reg_mean _ fun x _ ↦ a.reg i x).mul (regular_of_continuous (cont_stock _ _ _))

theorem reg_flow : Regular (flow I a U) := reg_sum fun j _ ↦ reg_label I a U j

theorem flow_deriv (t : ℝ) :
    HasDerivWithinAt (fun u ↦ 1 - stock I a U u) (flow I a U t) (Ici t) t := by
  convert (stock_drift I a U t).const_sub (1 : ℝ) using 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [drift, total_const, pass, mean_sub, mean_const, trigger]
  ring

theorem integral_flow {s t : ℝ} (hst : s ≤ t) :
    (∫ u in s..t, flow I a U u) = stock I a U s - stock I a U t := by
  have he := integrate hst (continuous_const.sub (cont_stock I a U)).continuousOn
    (fun u _ ↦ flow_deriv I a U u) (reg_flow I a U)
  simpa using he

/-- Probability of stopping at `i` in the game restricted to `U`, for `i ∈ U`. -/
def chosen :=
  ∫ t in (0 : ℝ)..1, trigger I a i t * stock I a (U.erase i) t

theorem sum_chosen : ∑ j ∈ U, chosen I a U j = 1 - stock I a U 1 := by
  have he := integral_flow I a U (s := 0) (t := 1) zero_le_one
  unfold flow at he
  rw [stock_zero, intervalIntegral.integral_finsetSum
    (fun j _ ↦ (reg_label I a U j).int _ _)] at he
  exact he

theorem chosen_cap (h : ∀ t ∈ Icc (0 : ℝ) 1,
    7 * trigger I a i t ≤ ∑ j ∈ U.erase i, trigger I a j t) :
    chosen I a U i ≤ 1/7 := by
  have he : 7 * chosen I a U i ≤ ∫ t in (0 : ℝ)..1, flow I a (U.erase i) t := by
    rw [chosen, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((reg_label I a U i).int _ _).const_mul _) ((reg_flow I a _).int _ _) fun t ht ↦ ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (h t ht) (stock_nn I a _ ht)).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (stock_sub I a _ (erase_subset _ _) ht) (trigger_mem I a j t).1
  rw [integral_flow I a _ zero_le_one, stock_zero] at he
  linarith only [he, stock_nn I a (U.erase i) (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]

theorem chosen_reward (f : Fin n → ℝ)
    (hp : ∀ j ∈ U, ∀ t ∈ Icc (0:ℝ) 1, trigger I a j t * f j ≤ Date.price I a j t) :
    ∑ j ∈ U, chosen I a U j * f j ≤ ∫ t in (0:ℝ)..1, density I a U t := by
  unfold density chosen
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦
    ((reg_price I a j).mul (regular_of_continuous (cont_stock I a _))).int _ _)]
  refine sum_le_sum fun j hj ↦ ?_
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((reg_label I a U j).int _ _).mul_const _)
    (((reg_price I a j).mul (regular_of_continuous (cont_stock I a _))).int _ _) fun t ht ↦ ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hp j hj t ht) (stock_nn I a _ ht)

theorem subset_pay (S : Finset (Fin n)) (h : ℝ) :
    (∫ t in (0:ℝ)..1, density I a S t) + d*h * (∫ t in (0:ℝ)..1, stock I a S t) ≤
      val I d S h := by
  have he := gap_nn I (d*h) a S (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  rw [gap, optTotal, Window.total_zero, sub_zero, tailPay_eq,
    val_eq_of_mul_eq I (d*h) d S (mul_one (d*h))] at he
  exact sub_nonneg.mp he

end ProphetSeparation.Wait
