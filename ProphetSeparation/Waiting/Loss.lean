module

public import ProphetSeparation.Waiting.Cap
public import ProphetSeparation.Window.Credits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Regret of a date rule with time payments

`gap_eq` recovers the remaining shortfall on every family of labels by integrating
the local regret against actual pending states. The rule receives waiting pay
exactly while it is active.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date
open Window (cost total)

variable (a : Rule n) (U : Finset (Fin n))

/-- Loss at one type with other labels in `U`, averaged over surviving states. -/
def penalty (i : Fin n) (v t : ℝ) :=
  total I a U (fun S ↦ cost v (a.accept i v t) (val I d S (1-t))) t

/-- Regret per unit time across all labels of a family. -/
def loss (t : ℝ) := ∑ i ∈ U, (I i).mean (fun v ↦ penalty I d a (U.erase i) i v t)

/-- Expected waiting value on all surviving states, before dividing by stock. -/
def optTotal (t : ℝ) := total I a U (fun S ↦ val I d S (1-t)) t

/-- Prize and time payment rates of a live family. -/
def income (t : ℝ) := density I a U t + d * stock I a U t

/-- Future reward of the date rule, weighted by the probability of survival. -/
def tailPay (t : ℝ) := ∫ u in t..1, income I d a U u

/-- Remaining regret on the family, before dividing by stock. -/
def gap (t : ℝ) := optTotal I d a U t - tailPay I d a U t


theorem penalty_nn (i : Fin n) (v : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ penalty I d a U i v t := by
  exact Window.total_nn I a U _ ht fun _ _ ↦ Window.cost_nn _ _ (a.bounds i v _)

theorem loss_nn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ loss I d a U t := by
  exact sum_nonneg fun i _ ↦ mean_nn _ fun v _ ↦ penalty_nn I d a _ i v ht

theorem reg_penalty (i : Fin n) (v : ℝ) : Regular (penalty I d a U i v) := by
  refine reg_sum fun S _ ↦ (regular_of_continuous (Window.cont_mass I a U S)).mul ?_
  have hc : Continuous fun t ↦ val I d S (1-t) :=
    (cont_val I d S).comp (continuous_const.sub continuous_id')
  exact (regular_of_continuous (continuous_const.max hc)).sub
    (((reg_const _).mul (a.reg i v)).add
      (((reg_const _).sub (a.reg i v)).mul (regular_of_continuous hc)))

theorem reg_loss : Regular (loss I d a U) := by
  exact reg_sum fun i _ ↦ reg_mean _ fun v _ ↦ reg_penalty I d a _ i v

private theorem branch_cost (i : Fin n) (t : ℝ) :
    (I i).mean (fun v ↦ penalty I d a U i v t) + price I a i t * stock I a U t =
      total I a U (fun S ↦ (I i).mean (fun v ↦ max v (val I d S (1-t)))) t -
      total I a U (fun S ↦ pass I a i t * val I d S (1-t)) t := by
  rw [mul_comm, ← Window.total_const]
  unfold penalty total price pass Law.mean
  simp only [mul_sum]
  rw [sum_comm (s := (I i).support), ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [sum_mul, mul_sum]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by unfold cost; ring

theorem reg_income : Regular (income I d a U) := by
  exact (reg_density I a U).add ((reg_const _).mul (regular_of_continuous (cont_stock I a U)))

theorem optTotal_eq :
    optTotal I d a U = aggregate I a U (fun S t ↦ scaledVal I d S (1-t)) := by
  funext t
  rw [optTotal, Window.total_eq]
  rfl

theorem cont_optTotal : Continuous (optTotal I d a U) := by
  rw [optTotal_eq]
  exact cont_aggregate U I a fun S ↦
    (cont_scaledVal I d S).comp (continuous_const.sub continuous_id')

theorem optTotal_deriv (t : ℝ) :
    HasDerivWithinAt (optTotal I d a U)
      (-(loss I d a U t + income I d a U t)) (Ici t) t := by
  have he : loss I d a U t + density I a U t =
      (∑ i ∈ U, total I a (U.erase i) (fun S ↦ (I i).mean
        (fun v ↦ max v (val I d S (1-t)))) t) -
      ∑ i ∈ U, total I a (U.erase i) (fun S ↦ pass I a i t * val I d S (1-t)) t := by
    unfold loss density
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ branch_cost I d a _ i t
  rw [optTotal_eq, income, ← add_assoc, he, ← Window.expose, ← Window.expose,
    ← mass_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  convert aggregate_deriv U I a (fun S ↦ calendar_deriv I d S t) using 1
  refine sum_congr rfl fun S _ ↦ ?_
  have hp (i) (hi : i ∈ S) : pass I a i t * scaledVal I d (S.erase i) (1-t) =
      pass I a i t * val I d (S.erase i) (1-t) * (1-t)^(S.card-1) := by
    rw [scaledVal, card_erase_of_mem hi]
    ring
  rw [sum_congr rfl hp]
  simp only [full, mass, ← sum_mul, ← mul_sum]
  ring

@[simp] theorem optTotal_one : optTotal I d a U 1 = 0 := by
  rw [optTotal_eq]
  simp [aggregate, scaledVal_zero]

/-- All remaining regret is the integral of the nonnegative local losses. -/
theorem gap_eq {t : ℝ} (ht : t ≤ 1) : gap I d a U t = ∫ u in t..1, loss I d a U u := by
  have h := integrate (g := fun u ↦ -(1 : ℝ) * (loss I d a U u + income I d a U u)) ht
    (cont_optTotal I d a U).continuousOn
    (fun u _ ↦ by rw [neg_one_mul]; exact optTotal_deriv I d a U u)
    ((reg_const _).mul ((reg_loss I d a U).add (reg_income I d a U)))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((reg_loss I d a U).int _ _) ((reg_income I d a U).int _ _),
    optTotal_one] at h
  unfold gap tailPay
  linarith only [h]

theorem gap_nn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ gap I d a U t := by
  rw [gap_eq I d a U ht.2]
  exact intervalIntegral.integral_nonneg ht.2 fun _ h ↦ loss_nn I d a U ⟨ht.1.trans h.1, h.2⟩

theorem gap_mono : AntitoneOn (gap I d a U) (Icc 0 1) := by
  intro s hs t ht hst
  have hi := reg_loss I d a U
  rw [gap_eq I d a _ hs.2, gap_eq I d a _ ht.2,
    ← intervalIntegral.integral_add_adjacent_intervals (hi.int s t) (hi.int t 1)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hst
    fun _ h ↦ loss_nn I d a U ⟨hs.1.trans h.1, h.2.trans ht.2⟩)

theorem tailPay_eq (t : ℝ) : tailPay I d a U t =
    Window.tailPay I a U t + d * ∫ u in t..1, stock I a U u := by
  rw [tailPay, Window.tailPay, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_add ((reg_density I a U).int _ _)
    (((cont_stock I a U).const_mul d).intervalIntegrable _ _)

theorem gap_zero : gap I d a univ 0 = regret I d a := by
  rw [gap, optTotal, Window.total_zero, sub_zero, regret, pay, payment_eq, tailPay_eq]
  rfl

/-- Exact regret identity for first-eligible date rules under time payments. -/
theorem regret_eq : regret I d a = ∫ t in (0 : ℝ)..1, loss I d a univ t := by
  rw [← gap_zero, gap_eq I d a _ zero_le_one]

theorem gap_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : gap I d a univ t ≤ regret I d a := by
  rw [← gap_zero]
  exact gap_mono I d a _ ⟨le_rfl, zero_le_one⟩ ht ht.1

theorem regret_nn : 0 ≤ regret I d a := by
  rw [← gap_zero]
  exact gap_nn I d a _ ⟨le_rfl, zero_le_one⟩

theorem pay_le : pay I d a ≤ val I d univ 1 := by
  exact sub_nonneg.mp (regret_nn I d a)

end ProphetSeparation.Wait
