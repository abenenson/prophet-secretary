module

public import ProphetSeparation.Window.Scarce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concentration of near-certain winners

For independent events, twice the union probability is at most the
expected number of hits plus the probability of exactly one hit.
The Border inequality then puts almost all the near-certain winners
on one identity. The argument is independent of tie breaking.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (x : Fin n → ℝ)

/-- Probability of exactly one hit among the indicated labels. -/
def singleHit (S : Finset (Fin n)) :=
  ∑ i ∈ S, x i * ∏ j ∈ S.erase i, (1 - x j)

theorem single_insert {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    singleHit x (insert i S) =
      x i * (∏ j ∈ S, (1 - x j)) + (1-x i) * singleHit x S := by
  rw [singleHit, sum_insert hi, erase_insert hi, singleHit, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
    prod_insert (notMem_mono (erase_subset _ _) hi), mul_left_comm]

theorem union_bounds (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (S : Finset (Fin n)) :
    singleHit x S ≤ 1 - ∏ i ∈ S, (1 - x i) ∧
    2 * (1 - ∏ i ∈ S, (1 - x i)) ≤ (∑ i ∈ S, x i) + singleHit x S := by
  induction S using Finset.induction_on with
  | empty => simp [singleHit]
  | @insert i S hi ih =>
    rw [single_insert x hi, prod_insert hi, sum_insert hi]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr (hx i).2),
        mul_nonneg (hx i).1 (sub_nonneg.mpr
          (prod_le_one₀ (s := S) (f := fun j ↦ 1 - x j)
            (fun j _ ↦ sub_nonneg.mpr (hx j).2) (fun j _ ↦ sub_le_self _ (hx j).1)))]
    · linarith only [ih.2, mul_le_mul_of_nonneg_left ih.1 (hx i).1]

theorem concentrated (hn : 0 < n) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (h : 0.999 * ∑ i, x i ≤ 1 - ∏ i, (1 - x i)) :
    ∃ j, 1 - ∏ i ∈ univ.erase j, (1 - x i) ≤ 0.003 := by
  by_contra! he
  have hs : singleHit x univ ≤ 0.997 * ∑ i, x i := by
    rw [singleHit, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (x i)]
    exact mul_le_mul_of_nonneg_right (by linarith [he i]) (hx i).1
  have hu : (∑ i, x i) ≤ 0 := by linarith [(union_bounds x hx univ).2]
  let j : Fin n := ⟨0,hn⟩
  have hb := union_bounds x hx (univ.erase j)
  have hl : ∑ i ∈ univ.erase j, x i ≤ 0 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ (hx k).1).trans hu
  linarith [he j]

variable (I : Instance n) (w : Selector n)

/-- Candidate for selection by the prophet at a nonnegligible value. -/
def winner (i : Fin n) (v : ℝ) := if 0.0001 ≤ v then choiceProb I w i v else 0

def certain (i : Fin n) (v : ℝ) :=
  0.0001 ≤ v ∧ 0.999 < choiceProb I w i v

instance (i : Fin n) (v : ℝ) : Decidable (certain I w i v) := by
  unfold certain
  infer_instance

def sureWin (i : Fin n) (v : ℝ) := if certain I w i v then choiceProb I w i v else 0

theorem winner_mem (i : Fin n) (v : ℝ) :
    winner I w i v ∈ Icc (0 : ℝ) (hit 0.0001 v) := by
  unfold winner hit
  split
  · exact choiceProb_mem I w i v
  · exact ⟨le_rfl,le_rfl⟩

theorem sure_le (i : Fin n) (v : ℝ) :
    sureWin I w i v ∈ Icc (0 : ℝ) (winner I w i v) := by
  rw [sureWin]
  split
  · rename_i h
    rw [winner, ite_eq_left h.1]
    exact ⟨(choiceProb_mem I w i v).1, le_rfl⟩
  exact ⟨le_rfl,(winner_mem I w i v).1⟩

theorem certain_concentrated (hn : 0 < n) :
    ∃ j, ∑ i ∈ univ.erase j, (I i).mean (sureWin I w i) ≤ 0.003 := by
  let p (i : Fin n) (v : ℝ) := if certain I w i v then (1 : ℝ) else 0
  let r (i : Fin n) := (I i).mean (p i)
  have hr (i) : r i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨mean_nn _ fun v _ ↦ by unfold p; split <;> norm_num, ?_⟩
    exact le_trans (mean_mono (I i) (f := p i) (g := fun _ ↦ 1)
      fun v _ ↦ by unfold p; split <;> norm_num) (mean_const _ _).le
  have hl : 0.999 * ∑ i, r i ≤ 1 - ∏ i, (1-r i) := by
    refine le_trans ?_ (border I w univ (certain I w))
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [show r i = (I i).mean (p i) from rfl, ← mean_mul]
    refine mean_mono _ fun v _ ↦ ?_
    unfold p
    split
    · rename_i h
      rw [mul_one]
      exact h.2.le
    · rw [mul_zero]
  obtain ⟨j, hj⟩ := concentrated r hn hr hl
  exact ⟨j, (border I w (univ.erase j) (certain I w)).trans hj⟩

theorem winner_sum (j : Fin n) :
    ∑ i ∈ univ.erase j, (I i).mean (winner I w i) ≤
      (∑ i ∈ univ.erase j, (I i).mean (sureWin I w i)) + amount I (scarce I w j) := by
  have he : amount I (scarce I w j) = ∑ i ∈ univ.erase j, (I i).mean (scarce I w j i) := by
    rw [amount, ← add_sum_erase _ _ (mem_univ j)]
    rw [show scarce I w j j = fun _ ↦ 0 by ext; simp [scarce], mean_const, zero_add]
  rw [he, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← mean_add]
  have hn := (mem_erase.mp hi).1.symm
  refine mean_mono _ fun v _ ↦ ?_
  have hm := choiceProb_mem I w i v
  unfold winner sureWin scarce
  unfold certain
  split_ifs <;> grind

/-- If low-score types are scarce away from each substantial label,
one label accounts for all but 0.005 of the relevant winning mass. -/
theorem one_dominant (hn : 0 < n) (hh : ∃ i, 0.001 ≤ rate I 0.0001 i)
    (hs : ∀ j, 0.001 ≤ rate I 0.0001 j → amount I (scarce I w j) < 0.001) :
    ∃ j, ∑ i ∈ univ.erase j, (I i).mean (winner I w i) ≤ 0.005 := by
  obtain ⟨k,hk⟩ := certain_concentrated I w hn
  by_cases hr : 0.001 ≤ rate I 0.0001 k
  · exact ⟨k, (winner_sum I w k).trans (by linarith [hs k hr])⟩
  obtain ⟨j,hj⟩ := hh
  have he : (I k).mean (sureWin I w k) ≤ rate I 0.0001 k :=
    mean_mono _ fun v _ ↦ (sure_le I w k v).2.trans (winner_mem I w k v).2
  have hx : ∑ i ∈ univ.erase j, (I i).mean (sureWin I w i) ≤
      ∑ i, (I i).mean (sureWin I w i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦
      mean_nn _ fun v _ ↦ (sure_le I w i v).1
  rw [← add_sum_erase _ _ (mem_univ k)] at hx
  exact ⟨j, (winner_sum I w j).trans (by linarith [hs j hj])⟩

end ProphetSeparation.Window
