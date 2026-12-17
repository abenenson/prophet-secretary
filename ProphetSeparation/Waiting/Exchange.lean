module

public import ProphetSeparation.Waiting.Occupation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Replacing reach bonuses by waiting rewards

A bonus is paid on reaching its label, whether or not the offer is taken.
`wait_le_bonus` bounds the optimal waiting value by any Bellman upper bound
for the bonus game, provided the total bonuses cover waiting to expiry.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


variable (b : Fin n → ℝ) {S : Finset (Fin n)} {t : ℝ}

/-- Scaled expected reach bonuses of the optimal waiting rule. -/
def bonuses (S : Finset (Fin n)) (t : ℝ) :=
  ∑ i ∈ S, b i * reachVol I d i S t

/-- Replace the waiting reward of the rule by reach bonuses, retaining the prize. -/
def adjustment (S : Finset (Fin n)) (t : ℝ) :=
  bonuses I d b S t - d * waitVol I d S t

/-- Scaled full payoff of that rule under the bonus objective. -/
def corrected (S : Finset (Fin n)) (t : ℝ) :=
  scaledVal I d S (1-t) + adjustment I d b S t

/-- A Bellman upper bound for payments on reaching each label. -/
def BonusBound (B : Finset (Fin n) → ℝ) : Prop :=
  0 ≤ B ∅ ∧ ∀ S, (∑ i ∈ S, ((I i).mean (fun x ↦ max x (B (S.erase i))) + b i)) ≤
    S.card * B S


theorem bonuses_deriv (hd : 0 ≤ d) (S : Finset (Fin n)) (t : ℝ) :
    HasDerivWithinAt (bonuses I d b S)
      (-(∑ i ∈ S, ((1-t)^(S.card-1) * b i +
        prob I d S i t * bonuses I d b (S.erase i) t))) (Ici t) t := by
  have he : (∑ i ∈ S, b i * ∑ j ∈ S.erase i,
      prob I d S j t * reachVol I d i (S.erase j) t) =
      ∑ j ∈ S, prob I d S j t * bonuses I d b (S.erase j) t := by
    simp only [bonuses, mul_sum, mul_left_comm (b _)]
    apply sum_comm'
    simp [and_left_comm, and_assoc, ne_comm]
  convert HasDerivWithinAt.fun_sum (u := S)
    (fun i hi ↦ (reach_deriv I d hd hi t).const_mul (b i)) using 1
  · rfl
  simp only [mul_neg, sum_neg_distrib, mul_add, sum_add_distrib]
  rw [he, ← mul_sum, ← sum_mul]
  ring

theorem corrected_deriv (hd : 0 ≤ d) (S : Finset (Fin n)) (t : ℝ) :
    HasDerivWithinAt (corrected I d b S)
      (-(∑ i ∈ S, ((1-t)^(S.card-1) * (full I d S i (1-t) + b i) +
        prob I d S i t * adjustment I d b (S.erase i) t))) (Ici t) t := by
  convert (calendar_deriv I d S t).add
    ((bonuses_deriv I d b hd S t).sub ((wait_deriv I d hd S t).const_mul d)) using 1
  · rfl
  simp only [adjustment, mul_neg, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_sum,
    mul_left_comm d (prob _ _ _ _ _)]
  ring

theorem cont_corrected (hd : 0 ≤ d) (S : Finset (Fin n)) : Continuous (corrected I d b S) := by
  refine ((cont_scaledVal I d S).comp (continuous_const.sub continuous_id')).add ?_
  exact (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (cont_reach I d hd i S)).sub
    (continuous_const.mul (cont_wait I d hd S))

theorem corrected_one (S : Finset (Fin n)) : corrected I d b S 1 = 0 := by
  simp [corrected, sub_self, scaledVal_zero, adjustment, bonuses]

/-- The action taken at the waiting threshold is feasible for any alternative
continuation price. This comparison needs no upper bound on that threshold. -/
theorem change_threshold (S : Finset (Fin n)) (i : Fin n) (t p : ℝ) :
    full I d S i (1-t) + prob I d S i t * (p - val I d (S.erase i) (1-t)) ≤
      (I i).mean (fun x ↦ max x p) := by
  rw [full, prob, ← Window.mean_mul_right, ← Window.mean_add]
  refine Date.mean_mono _ fun x _ ↦ ?_
  unfold decline
  split
  · rename_i hx
    rw [max_eq_right hx.le, one_mul]
    linarith only [le_max_right x p]
  · rename_i hx
    rw [max_eq_left (not_lt.mp hx), zero_mul, add_zero]
    exact le_max_left _ _

variable {B : Finset (Fin n) → ℝ}

/-- A bonus Bellman bound applies even if the decisions are made at waiting prices. -/
theorem corrected_le (hd : 0 ≤ d) (hb : BonusBound I b B) (S : Finset (Fin n)) (ht : t ≤ 1) :
    corrected I d b S t ≤ (1-t)^S.card * B S := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    have hterm : corrected I d b S 1 ≤ (1-(1 : ℝ))^S.card * B S := by
      rw [corrected_one, sub_self]
      rcases S.eq_empty_or_nonempty with rfl | hs
      · simpa using hb.1
      · rw [zero_pow hs.card_pos.ne', zero_mul]
    refine backward ht (cont_corrected I d b hd S)
      (G := fun u ↦ (1-u)^S.card * B S) (by fun_prop)
      (fun u _ ↦ corrected_deriv I d b hd S u)
      (fun u _ ↦ ((((hasDerivAt_id' u).const_sub (1 : ℝ)).pow S.card).mul_const
        (B S)).hasDerivWithinAt) hterm fun u hu ↦ ?_
    have hx := sub_nonneg.mpr hu.2.le
    have he := mul_le_mul_of_nonneg_left (hb.2 S) (pow_nonneg hx (S.card-1))
    rw [mul_sum] at he
    suffices (∑ i ∈ S, ((1-u)^(S.card-1) * (full I d S i (1-u) + b i) +
        prob I d S i u * adjustment I d b (S.erase i) u)) ≤
        (1-u)^(S.card-1) * (S.card * B S) by linarith only [this]
    refine le_trans (sum_le_sum fun i hi ↦ ?_) he
    have h₁ := ih _ (erase_ssubset hi) hu.2.le
    rw [corrected, scaledVal, card_erase_of_mem hi] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (prob_mem I d S i u).1
    have h₃ := mul_le_mul_of_nonneg_left (change_threshold I d S i u (B (S.erase i)))
      (pow_nonneg hx (S.card-1))
    linarith only [h₂, h₃]

theorem adjustment_nn (hd : 0 ≤ d) (hb : ∀ i, 0 ≤ b i) (ht : t < 1)
    (hcover : d * (1-t) ≤ ∑ i ∈ S, b i) : 0 ≤ adjustment I d b S t := by
  have hp := sub_pos.mpr ht
  apply nonneg_of_mul_nonneg_right _ hp
  rw [adjustment, mul_sub, bonuses, mul_sum, sub_nonneg]
  rw [← mul_assoc, mul_comm (1-t) d]
  refine (mul_le_mul_of_nonneg_right hcover (wait_nn I d _ ht.le)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (waitVol_le_time_mul_reachVol I d hd hi ht.le) (hb i)

/-- Reach bonuses dominate the waiting reward if their sum covers expiry.
The condition on bonuses is imposed only at the initial state. -/
theorem wait_le_bonus (hd : 0 ≤ d) (hn : ∀ i, 0 ≤ b i) (hb : BonusBound I b B)
    (S : Finset (Fin n)) {h : ℝ} (hh : 0 < h) (hc : d*h ≤ ∑ i ∈ S, b i) :
    val I d S h ≤ B S := by
  have ha := adjustment_nn I d b (S := S) hd hn (t := 1-h) (by linarith) (by simpa)
  have hx := corrected_le I d b hd hb S (t := 1-h) (by linarith)
  rw [corrected, scaledVal, sub_sub_cancel] at hx
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_right ha).trans hx) (pow_pos hh _)

end ProphetSeparation.Wait
