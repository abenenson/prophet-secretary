module

public import ProphetSeparation.Window.Credits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High offers and continuation after a deletion

The expected excesses over a subgame's value sum to at most that
value: the Bellman identity cancels all remaining terms except the
single-deletion losses. This gives both the high-offer estimate and
the lower bound after deleting any one identity.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch branch_sum)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n)

def surplus (y v : ℝ) := max (v - y) 0

theorem surplus_nn (y v : ℝ) : 0 ≤ surplus y v := by
  exact le_max_right _ _

theorem surplus_sum (S : Finset (Fin n)) :
    ∑ i ∈ S, (I i).mean (surplus (value I S)) ≤ value I S := by
  have he (i) (_hi : i ∈ S) :
      (I i).mean (surplus (value I S)) ≤ branch I S i - value I (S.erase i) := by
    rw [le_sub_iff_add_le, ← mean_const (I i) (value I (S.erase i)), ← mean_add]
    refine mean_mono _ fun v _ ↦ ?_
    unfold surplus
    rcases le_total (v - value I S) 0 with hz | hz
    · rw [max_eq_right hz, zero_add]
      exact le_max_right _ _
    rw [max_eq_left hz]
    linarith [value_erase I S i, le_max_left v (value I (S.erase i))]
  have ht := sum_le_sum he
  rw [sum_sub_distrib, branch_sum] at ht
  have hd := drops I S
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hd
  exact ht.trans hd

theorem mean_le (i : Fin n) : (I i).mean id ≤ online I := by
  have he := branch_sum I {i}
  simp only [sum_singleton, card_singleton, Nat.cast_one, one_mul] at he
  exact (mean_mono (I i) (f := id) (g := fun v ↦ max v (value I (({i} : Finset _).erase i)))
    fun _ _ ↦ le_max_left _ _).trans (he.le.trans (value_le _ _))

theorem choice_surplus (w : Selector n) (i : Fin n) (y : ℝ) :
    (I i).mean (fun v ↦ choiceProb I w i v * v) ≤
      y * (I i).mean (choiceProb I w i) + (I i).mean (surplus y) := by
  rw [← mean_mul, ← mean_add]
  refine mean_mono _ fun v _ ↦ ?_
  have hm := choiceProb_mem I w i v
  have he : choiceProb I w i v * (v-y) ≤ surplus y v :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.1).trans
      (mul_le_of_le_one_left (surplus_nn y v) hm.2)
  linarith

theorem outside (h : Tight I) (j : Fin n) :
    0.13 ≤ value I (univ.erase j) := by
  obtain ⟨w, hw⟩ := exists_prophet_selector I (Nat.zero_le j.val |>.trans_lt j.isLt)
  let S := univ.erase j
  let r := value I S
  have hj : (I j).mean (fun v ↦ choiceProb I w j v * v) ≤ online I :=
    (mean_mono _ (g := id) fun v hv ↦
      mul_le_of_le_one_left ((I j).value_nonneg v hv) (choiceProb_mem I w j v).2).trans
      (mean_le I j)
  have hs := sum_le_sum (s := S) fun i _ ↦ choice_surplus I w i r
  rw [sum_add_distrib, ← mul_sum] at hs
  have hc : ∑ i ∈ S, (I i).mean (choiceProb I w i) ≤ 1 := by
    rw [← choice_total I w]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ ↦
      mean_nn _ fun v _ ↦ (choiceProb_mem I w i v).1
  have hm := mul_le_of_le_one_right (value_nn I S) hc
  rw [← add_sum_erase _ _ (mem_univ j), h.norm] at hw
  change 0.13 ≤ value I S
  dsimp only [r, S] at *
  linarith only [hs, hj, hw, hm, surplus_sum I (univ.erase j), cap I h]

theorem premium_le (h : Tight I) : ∑ i, premium I i ≤ 11 := by
  have he := surplus_sum I univ
  rw [value_univ] at he
  have hh : (0.09:ℝ) * ∑ i, premium I i ≤ online I := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun i _ ↦ ?_) he
    rw [premium, ← mean_mul]
    refine mean_mono _ fun v _ ↦ ?_
    rw [high]
    split
    · linarith [cap I h, show v-online I ≤ surplus (online I) v from le_max_left _ _]
    · rw [mul_zero]
      exact surplus_nn _ _
  linarith [cap I h]

theorem premium_ge (h : Tight I) (hn : 0 < n) : 0.2 ≤ ∑ i, premium I i := by
  obtain ⟨w, hw⟩ := exists_prophet_selector I hn
  have he (i : Fin n) :
      (I i).mean (fun v ↦ choiceProb I w i v * v) ≤
        0.8 * (I i).mean (choiceProb I w i) + premium I i := by
    rw [premium, ← mean_mul, ← mean_add]
    refine mean_mono _ fun v hv ↦ ?_
    obtain ⟨hl, hu⟩ := choiceProb_mem I w i v
    rw [high]
    split
    · linarith [mul_le_of_le_one_left ((I i).value_nonneg v hv) hu]
    · rw [add_zero, mul_comm (0.8:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) hl
  have hh := sum_le_sum (s := univ) fun i _ ↦ he i
  rw [hw, h.norm, sum_add_distrib, ← mul_sum, choice_total] at hh
  linarith

end ProphetSeparation.Window
