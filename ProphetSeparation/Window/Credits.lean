module

public import ProphetSeparation.Window.Expectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging expiry and regret

Exact conditional type probabilities fix both the mean payment and
the probability of reaching expiry. The only upper estimate used here
is the assumption that the adaptive value is close to the guarantee.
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

/-- Target just below the best guarantee. -/
def target := c_first - epsilon

theorem target_lt : target < c_first := by
  unfold target epsilon
  exact sub_lt_self _ (by positivity)

theorem target_lo : 0.49 < target := by
  unfold target epsilon
  have h := classical_le_c_first
  rw [Real.exp_neg, ← one_div] at h
  have he : 1 / Real.exp 1 ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  linarith

theorem target_hi : target < 0.7223 := by
  exact target_lt.trans (c_first_lt.trans_eq (by norm_num))

theorem target_pos : 0 < target := by
  exact lt_trans (by norm_num) target_lo

/-- A hypothetically tight finite instance, in units of its prophet benchmark. -/
structure Tight : Prop where
  norm : prophet I = 1
  close : online I ≤ c_first + epsilon

theorem cap (h : Tight I) : online I ≤ 0.7223 := by
  refine h.close.trans ?_
  unfold epsilon
  linarith [c_first_bound]

/-- Selection density conditional on the value of a given identity. -/
def pick (i : Fin n) (v t : ℝ) :=
  a.accept i v t * stock I a (univ.erase i) t

theorem reg_pick (i : Fin n) (v : ℝ) : Regular (pick I a i v) := by
  exact (a.reg i v).mul (regular_of_continuous (cont_stock I a _))

theorem pick_mem (i : Fin n) (v : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pick I a i v t ∈ Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg (a.bounds i v t).1 (stock_nn I a _ ht),
    (mul_le_of_le_one_right (a.bounds i v t).1 (stock_le_one I a _ ht.1 ht.2)).trans
    (a.bounds i v t).2⟩

theorem expiry_deriv (t : ℝ) :
    HasDerivWithinAt (fun s ↦ 1 - stock I a univ s)
      (amount I (fun i v ↦ pick I a i v t)) (Ici t) t := by
  convert (stock_drift I a univ t).const_sub (1 : ℝ) using 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold pick drift pass
  rw [mean_mul_right, mean_sub, mean_const, total_const]
  ring

theorem expiry : amount I (select I a) = 1 - stock I a univ 1 := by
  have he := integrate (a := (0 : ℝ)) (b := 1)
    (g := fun t ↦ amount I (fun i v ↦ pick I a i v t)) zero_le_one
    (continuous_const.sub (cont_stock I a univ)).continuousOn
    (fun t _ ↦ expiry_deriv I a t)
    (reg_sum fun i _ ↦ reg_mean _ fun v _ ↦ reg_pick I a i v)
  rw [integral_amount I _ (fun i v _ ↦ reg_pick I a i v), Pi.sub_apply, Pi.sub_apply, stock_zero, sub_self, sub_zero] at he
  exact he

variable (w : Selector n) (m : Mix (Rule n))

/-- Exact credits for an offline optimal selector and a lower estimate on time. -/
structure Credited : Prop where
  optimal : amount I (fun i v ↦ choiceProb I w i v * v) = prophet I
  time : target ≤ m.avg (wait I)
  eq : ∀ i v, m.avg (fun e ↦ select I e i v) = target * choiceProb I w i v

theorem credited (hn : 0 < n)
    (hw : amount I (fun i v ↦ choiceProb I w i v * v) = prophet I) :
    ∃ μ : Mix (Rule n), Credited I w μ := by
  obtain ⟨μ, h₁, h₂⟩ := credits I hn w target_pos target_lt
  exact ⟨μ, hw, h₁, h₂⟩

theorem avg_expiry (h : Credited I w m) :
    m.avg (fun e ↦ stock I e univ 1) = 1 - target := by
  have he := avg_amount m I (fun e ↦ select I e)
  simp only [expiry, avg_sub, m.avg_const, h.eq, amount_mul,
    show amount I (choiceProb I w) = 1 from choice_total I w] at he
  linarith

theorem avg_payment (h : Credited I w m) :
    m.avg (payment I) = target * prophet I := by
  have he : payment I = fun e ↦ amount I (fun i v ↦ v * select I e i v) := rfl
  rw [he, avg_amount, ← h.optimal, ← amount_mul]
  refine amount_congr I fun i v _ ↦ ?_
  rw [m.avg_mul, h.eq]
  ring

theorem avg_regret (h : Credited I w m) (ht : Tight I) :
    m.avg (regret I) ≤ 2 * epsilon := by
  unfold regret
  rw [avg_sub, m.avg_const, avg_payment I w m h, ht.norm, mul_one]
  unfold target
  linarith [ht.close]

end ProphetSeparation.Window
