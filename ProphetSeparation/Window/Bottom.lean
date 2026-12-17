module

public import ProphetSeparation.Window.Cut
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected value below a cut

A winner lies below a given cut if and only if all independent labels
miss. This event selects a lower segment of the maximum distribution.
Its contribution in normalized units is at most its probability.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (w : Selector n) (z : Key n)

def bottomWin (i : Fin n) (v : ℝ) :=
  choiceProb I w i v * (1 - closedHit z i v)

theorem bottom_mem (i : Fin n) (v : ℝ) :
    bottomWin I w z i v ∈ Icc (0:ℝ) (1-closedHit z i v) := by
  have h := sub_nonneg.mpr (closed_mem z i v).2
  exact ⟨mul_nonneg (choiceProb_mem I w i v).1 h,
    mul_le_of_le_one_left h (choiceProb_mem I w i v).2⟩

theorem bottom_prob (hw : Ranked w) :
    amount I (bottomWin I w z) =
      ∏ i, (1 - (I i).mean (closedHit z i)) := by
  have he (i) : (I i).mean (fun v ↦ 1-closedHit z i v) = 1 - (I i).mean (closedHit z i) := by
    rw [mean_sub, mean_const]
  simp_rw [← he]
  rw [← joint_prod]
  unfold amount bottomWin
  rw [choice_transfer I w univ (fun i v ↦ 1-closedHit z i v)]
  refine congrArg (joint I) (funext fun x ↦ ?_)
  rw [ite_eq_left (mem_univ _)]
  by_cases h : z ≤ key (w x) (x (w x))
  · have hv : 1 - closedHit z (w x) (x (w x)) = 0 := by rw [closedHit, ite_eq_left h, sub_self]
    rw [hv, prod_eq_zero (mem_univ (w x)) hv]
  have hk (i) : closedHit z i (x i) = 0 := ite_eq_right (fun e ↦ h (e.trans (hw x i)))
  simp [hk]

theorem bottom_value (ht : Tight I) (hw : Ranked w) :
    amount I (fun i v ↦ bottomWin I w z i v * v) ≤ amount I (bottomWin I w z) := by
  let y := (ofLex z).1
  rcases le_total y 1 with hy | hy
  · refine amount_mono I fun i v _ ↦ ?_
    by_cases h : z ≤ key i v
    · simp [bottomWin, closedHit, h]
    have hv : v ≤ y := Prod.Lex.monotone_fst _ _ (lt_of_not_ge h).le
    exact mul_le_of_le_one_right (bottom_mem I w z i v).1 (hv.trans hy)
  have he (i : Fin n) (v : ℝ) :
      bottomWin I w z i v * v + choiceProb I w i v ≤
        choiceProb I w i v * v + bottomWin I w z i v := by
    unfold bottomWin closedHit
    split
    · rename_i h
      have hv : y ≤ v := Prod.Lex.monotone_fst _ _ h
      simp only [sub_self, mul_zero, zero_mul, zero_add, add_zero]
      exact le_mul_of_one_le_right (choiceProb_mem I w i v).1 (hy.trans hv)
    · simp [add_comm]
  have hh := amount_mono I (fun i v _ ↦ he i v)
  rw [amount_add, amount_add, ranked_optimal I hw, ht.norm,
    show amount I (choiceProb I w) = 1 from choice_total I w] at hh
  linarith

theorem miss_upper (p : Fin n → ℝ) (hp : ∀ i, p i ≤ 1) :
    (∏ i, (1-p i)) ≤ Real.exp (-(∑ i, p i)) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hp i)) fun i _ ↦ ?_
  linarith [Real.add_one_le_exp (-p i)]

theorem bottom_upper (hw : Ranked w) {q : ℝ}
    (hz : min q n ≤ amount I (closedHit z)) :
    amount I (bottomWin I w z) ≤ Real.exp (-q) := by
  rcases le_total q (n:ℝ) with hn | hn
  · rw [min_eq_left hn] at hz
    rw [bottom_prob I w z hw]
    have hp (i) : (I i).mean (closedHit z i) ≤ 1 :=
      (mean_mono _ (g := fun _ ↦ 1) fun v _ ↦ (closed_mem z i v).2).trans_eq (mean_const _ _)
    exact (miss_upper _ hp).trans (Real.exp_le_exp.mpr (neg_le_neg hz))
  rw [min_eq_right hn] at hz
  have he := amount_mono I (fun i v _ ↦ (bottom_mem I w z i v).2)
  rw [amount_sub, amount_one] at he
  linarith [Real.exp_pos (-q)]

theorem exp_bound (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (2.718 : ℝ)⁻¹ ^ k := by
  have h : 2.718 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, inv_pow]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
  exact (pow_le_pow_left₀ (by norm_num) h k).trans_eq (by rw [← Real.exp_nat_mul, mul_one])

end ProphetSeparation.Window
