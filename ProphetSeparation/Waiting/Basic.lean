module

public import ProphetSeparation.Window.Subgames
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bellman values with waiting rewards

The remaining duration is `h` and the waiting rate is `d`. Stopping after time `u`
pays the selected offer plus `d * u`. Expiry pays `d * h`, even if all labels
have already passed. The net recursion subtracts this expiry payoff up front.

`val_zero_rate_subset` and `val_zero_rate` identify the zero-rate values with the
ordinary Bellman recursion. `pay_zero_rate` does the same for date rules.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)

/-- Net value with recursion depth equal to the number of pending labels.
At the first arrival the remaining fraction `z` has density `z ^ k` per identity. -/
def netAux : ℕ → Finset (Fin n) → ℝ → ℝ
  | 0, _, _ => 0
  | k + 1, S, h =>
    ∑ i ∈ S, ∫ z in (0 : ℝ)..1, z ^ k * (I i).mean fun x ↦
      max (x - d * h * z) (netAux k (S.erase i) (h * z))

/-- Value above the expiry payoff at waiting rate `d` and remaining duration `h`. -/
def net (S : Finset (Fin n)) (h : ℝ) := netAux I d S.card S h

/-- Bellman value at waiting rate `d` with remaining duration `h`. Expiry pays `d * h`. -/
def val (S : Finset (Fin n)) (h : ℝ) := net I d S h + d * h

/-- Total reward multiplied by the volume of the possible future dates. -/
def scaledVal (S : Finset (Fin n)) (h : ℝ) := h ^ S.card * val I d S h

/-- Expected prize plus the reward for waiting at rate `d`, up to stopping or expiry. -/
def pay (a : Date.Rule n) := Date.payment I a + d * Date.wait I a

/-- Shortfall of the date rule from the waiting optimum on a unit interval. -/
def regret (a : Date.Rule n) := val I d univ 1 - pay I d a

/-- A date table at zero waiting rate earns exactly its ordinary payment. -/
@[simp] theorem pay_zero_rate (a : Date.Rule n) : pay I 0 a = Date.payment I a := by
  simp [pay]

@[simp] theorem net_empty (h : ℝ) : net I d ∅ h = 0 := by
  rfl

@[simp] theorem val_empty (h : ℝ) : val I d ∅ h = d * h := by
  simp [val]

/-- A first-arrival interval has total weight one after summing over labels. -/
theorem integral_const_branch (k : ℕ) (v : ℝ) :
    (∫ z in (0 : ℝ)..1, z ^ k * v) = v / (k + 1) := by
  rw [intervalIntegral.integral_mul_const, integral_pow]
  simp [div_eq_mul_inv, mul_comm]

private theorem netAux_zero (k : ℕ) (S : Finset (Fin n)) (h : ℝ)
    (hk : S.card = k) (hz : d * h = 0) :
    netAux I d k S h = bellman I k S := by
  induction k generalizing S h with
  | zero => rfl
  | succ k ih =>
    rw [netAux, bellman, nextMean, sum_div, hk, Nat.cast_succ]
    refine sum_congr rfl fun i hi ↦ ?_
    have he (z : ℝ) := ih (S.erase i) (h*z) (by rw [card_erase_of_mem hi, hk,
      Nat.succ_sub_one]) (by rw [← mul_assoc, hz, zero_mul])
    simp_rw [he, hz, zero_mul, sub_zero]
    exact integral_const_branch k _

/-- At zero waiting rate every subset has its original Bellman value. -/
theorem val_zero_rate_subset (S : Finset (Fin n)) (h : ℝ) :
    val I 0 S h = Clock.value I S := by
  rw [val, net, netAux_zero I 0 _ _ _ rfl (zero_mul _), zero_mul, add_zero]
  rfl

/-- With zero waiting rate the full game agrees exactly with the online model. -/
theorem val_zero_rate : val I 0 univ 1 = online I := by
  rw [val_zero_rate_subset, Window.value_univ]

/-- Continuous extension at zero remaining duration. -/
theorem val_zero_time (S : Finset (Fin n)) : val I d S 0 = Clock.value I S := by
  rw [val, net, netAux_zero I d _ _ _ rfl (mul_zero _), mul_zero, add_zero]
  rfl

theorem cont_netAux (k : ℕ) (S : Finset (Fin n)) : Continuous (netAux I d k S) := by
  induction k generalizing S with
  | zero => simp [netAux, continuous_const]
  | succ k ih =>
    simp only [show netAux I d (k+1) S = fun h ↦ ∑ i ∈ S,
        ∫ z in (0 : ℝ)..1, z ^ k * (I i).mean fun x ↦
          max (x - d * h * z) (netAux I d k (S.erase i) (h*z)) from rfl]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry Law.mean
    have hc := ih (S.erase i)
    fun_prop

theorem cont_net (S : Finset (Fin n)) : Continuous (net I d S) := by
  exact cont_netAux I d _ _

theorem cont_val (S : Finset (Fin n)) : Continuous (val I d S) := by
  exact (cont_net I d S).add (continuous_const.mul continuous_id')

end ProphetSeparation.Wait
