module

public import ProphetSeparation.Window.Totals
public import ProphetSeparation.Date.Future
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local cost of disagreeing with the optimal continuation

At a live arrival the benchmark for the action is the value on the
actual remaining subset. Integrating the costs below will recover the
entire difference between the rule and the adaptive policy.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date Clock
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (U : Finset (Fin n))

/-- Loss on an offer of value `v` accepted with probability `p`, with continuation `x`. -/
def cost (v p x : ℝ) := max v x - (v * p + (1-p) * x)

theorem cost_pass (v x p : ℝ) :
    (1-p) * (v-x) ≤ cost v p x := by
  unfold cost
  linarith [le_max_left v x]

theorem cost_take (v x p : ℝ) :
    p * (x-v) ≤ cost v p x := by
  unfold cost
  linarith [le_max_right v x]

theorem cost_nn (v x : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ cost v p x := by
  rcases le_total v x with h | h
  · exact (mul_nonneg hp.1 (sub_nonneg.mpr h)).trans (cost_take _ _ p)
  exact (mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr h)).trans (cost_pass _ _ p)

/-- Loss density conditional on the value of the current label.
`U` is the family of other labels. -/
def penalty (i : Fin n) (v t : ℝ) :=
  total I a U (fun S ↦ cost v (a.accept i v t) (value I S)) t

/-- Unconditional regret per unit time on a family of labels. -/
def loss (t : ℝ) := ∑ i ∈ U, (I i).mean (fun v ↦ penalty I a (U.erase i) i v t)

theorem penalty_nn (i : Fin n) (v : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ penalty I a U i v t := by
  exact total_nn I a U _ ht fun _ _ ↦ cost_nn _ _ (a.bounds i v _)

theorem loss_nn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ loss I a U t := by
  exact sum_nonneg fun i _ ↦ mean_nn _ fun v _ ↦ penalty_nn I a _ i v ht

theorem cont_mass (S : Finset (Fin n)) : Continuous (mass I a U S) := by
  exact (by fun_prop : Continuous (fun t : ℝ ↦ (1-t)^S.card)).mul (cont_past I a _)

theorem reg_penalty (i : Fin n) (v : ℝ) : Regular (penalty I a U i v) := by
  refine reg_sum fun S _ ↦ (regular_of_continuous (cont_mass I a U S)).mul ?_
  exact (reg_const _).sub (((reg_const _).mul (a.reg i v)).add
    (((reg_const _).sub (a.reg i v)).mul (reg_const _)))

theorem reg_loss : Regular (loss I a U) := by
  exact reg_sum fun i _ ↦ reg_mean _ fun v _ ↦ reg_penalty I a _ i v

private theorem branch_cost (i : Fin n) (t : ℝ) :
    (I i).mean (fun v ↦ penalty I a U i v t) + price I a i t * stock I a U t =
      total I a U (fun S ↦ (I i).mean (fun v ↦ max v (value I S))) t -
      total I a U (fun S ↦ pass I a i t * value I S) t := by
  rw [mul_comm, ← total_const]
  unfold penalty total price pass Law.mean
  simp only [mul_sum]
  rw [sum_comm (s := (I i).support), ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [sum_mul, mul_sum]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by unfold cost; ring

theorem value_deriv (t : ℝ) :
    HasDerivWithinAt (total I a U (value I))
      (-(loss I a U t + density I a U t)) (Ici t) t := by
  have he : loss I a U t + density I a U t =
      (∑ i ∈ U, total I a (U.erase i) (fun S ↦ (I i).mean (fun v ↦ max v (value I S))) t) -
      ∑ i ∈ U, total I a (U.erase i) (fun S ↦ pass I a i t * value I S) t := by
    unfold loss density
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ branch_cost I a _ i t
  rw [he, ← balance, neg_sub, ← sum_sub_distrib]
  convert total_deriv I a U (value I) t using 1
  exact sum_congr rfl fun i _ ↦ by simp only [total, mul_sub, sum_sub_distrib]

/-- Expected payment still to come from this family of labels. -/
def tailPay (t : ℝ) := ∫ u in t..1, density I a U u

/-- Unnormalized continuation regret on the surviving subsets. -/
def gap (t : ℝ) := total I a U (value I) t - tailPay I a U t

/-- The initial difference from the adaptive optimum. -/
def regret := online I - payment I a

theorem total_one : total I a U (value I) 1 = 0 := by
  refine sum_eq_zero fun S _ ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  · simp [mass, zero_pow h.card_pos.ne']

theorem gap_eq {t : ℝ} (ht : t ≤ 1) : gap I a U t = ∫ u in t..1, loss I a U u := by
  have h := integrate (g := fun u ↦ -(1 : ℝ) * (loss I a U u + density I a U u)) ht
    (cont_total I a U (value I)).continuousOn
    (fun u _ ↦ by rw [neg_one_mul]; exact value_deriv I a U u)
    ((reg_const _).mul ((reg_loss I a U).add (reg_density I a U)))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((reg_loss I a U).int _ _) ((reg_density I a U).int _ _),
    total_one] at h
  unfold gap tailPay
  linarith

theorem gap_nn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ gap I a U t := by
  rw [gap_eq I a U ht.2]
  exact intervalIntegral.integral_nonneg ht.2 fun _ h ↦ loss_nn I a U ⟨ht.1.trans h.1, h.2⟩

theorem gap_zero : gap I a univ 0 = regret I a := by
  rw [gap, total_zero, value_univ, regret, payment_eq, tailPay]

/-- Exact regret identity for independent uniform dates. -/
theorem regret_eq : regret I a = ∫ t in (0 : ℝ)..1, loss I a univ t := by
  rw [← gap_zero, gap_eq I a _ zero_le_one]

theorem gap_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    gap I a univ t ≤ regret I a := by
  have hi := reg_loss I a univ
  rw [gap_eq I a _ ht.2, regret_eq,
    ← intervalIntegral.integral_add_adjacent_intervals (hi.int 0 t) (hi.int t 1)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ht.1
    fun _ h ↦ loss_nn I a _ ⟨h.1, h.2.trans ht.2⟩)

theorem regret_nn : 0 ≤ regret I a := by
  rw [← gap_zero]
  exact gap_nn I a _ ⟨le_rfl, zero_le_one⟩

end ProphetSeparation.Window
