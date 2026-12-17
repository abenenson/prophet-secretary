module

public import ProphetSeparation.Window.Concentration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A policy protecting one named identity

Offer the named identity the last 0.73 of the horizon. For every other
identity, use its conditional winning probability as a time-independent
eligibility probability, ignoring values below the cutoff. This works
for an arbitrary rule for breaking offline ties.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (w : Selector n) (j : Fin n)

def named : Rule n where
  accept i v := if i = j then (windows (fun _ _ ↦ 0.73)).accept i v
    else fun _ ↦ winner I w i v
  bounds i v t := by
    split
    · exact (windows (fun _ _ ↦ 0.73)).bounds i v t
    · exact ⟨(winner_mem I w i v).1, (winner_mem I w i v).2.trans (hit_mem _ _).2⟩
  measurable i v := by
    split
    · exact (windows (fun _ _ ↦ 0.73)).measurable i v
    · exact measurable_const
  right i v t := by
    split
    · exact (windows (fun _ _ ↦ 0.73)).right i v t
    · exact continuousWithinAt_const

theorem named_survival {t : ℝ} (ht : 0 ≤ t) :
    survive I (named I w j) j t = 1 - max (0.73 - (1-t)) 0 := by
  have he : survive I (named I w j) j t = survive I (windows (fun _ _ ↦ 0.73)) j t := by
    simp only [survive, named, ite_true]
  rw [he, windows_survive I _ (by norm_num) j ht, Clock.survival, mean_const]

theorem named_time :
    0.73 ≤ ∫ t in (0 : ℝ)..1, survive I (named I w j) j t := by
  have h := cont_survive I (named I w j) j
  have h₁ : (∫ t in (0 : ℝ)..0.27, survive I (named I w j) j t) = 0.27 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1:ℝ))]
    · norm_num
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [named_survival I w j ht.1, max_eq_right (by linarith [ht.2]), sub_zero]
  have h₂ : (∫ t in (0.27 : ℝ)..1, survive I (named I w j) j t) =
      (∫ t in (0.27 : ℝ)..1, 1.27 - t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [named_survival I w j (by linarith [ht.1]), max_eq_left (by linarith [ht.1])]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ 0.27)
    (h.intervalIntegrable _ _), h₁, h₂, intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun t : ℝ ↦ t) from continuous_id).intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
  norm_num

theorem stock_union (a : Rule n) (U : Finset (Fin n)) :
    1 - ∑ i ∈ U, (1-survive I a i 1) ≤ stock I a U 1 := by
  induction U using Finset.induction_on with
  | empty => simp [stock]
  | @insert i U hi ih =>
    have ht : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
    have he : stock I a (insert i U) 1 = survive I a i 1 * stock I a U 1 :=
      prod_insert hi
    rw [sum_insert hi, he]
    linarith only [ih, mul_nonneg (sub_nonneg.mpr (survive_mem I a i zero_le_one).2)
      (sub_nonneg.mpr (stock_le_one I a U ht.1 ht.2))]

theorem named_others (h : ∑ i ∈ univ.erase j, (I i).mean (winner I w i) ≤ 0.005) :
    0.995 ≤ stock I (named I w j) (univ.erase j) 1 := by
  have he (i) (hi : i ∈ univ.erase j) :
      1 - survive I (named I w j) i 1 = (I i).mean (winner I w i) := by
    rw [← mean_active]
    simp [active, named, (mem_erase.mp hi).1]
  have hu := stock_union I (named I w j) (univ.erase j)
  rw [sum_congr rfl he] at hu
  linarith

theorem named_self (h : 0.995 ≤ stock I (named I w j) (univ.erase j) 1) (v : ℝ) :
    0.995 * 0.73 ≤ select I (named I w j) j v := by
  let a := named I w j
  have he : (∫ t in (0 : ℝ)..1, a.accept j v t) = 0.73 := by
    have hd : (∫ t in (0 : ℝ)..1, a.accept j v t) =
        ∫ t in (0 : ℝ)..1, (windows (fun _ _ ↦ 0.73)).accept j v t := by simp [a, named]
    rw [hd, ← intervalIntegral.integral_add_adjacent_intervals
      (((windows _).reg j v).int 0 0.27) (((windows _).reg j v).int _ _),
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 0.27)
        (f := (windows (fun _ _ ↦ 0.73)).accept j v)
        (g := fun _ ↦ (0:ℝ)) (fun t ht ↦ by simp [windows, show t < 1-0.73 by linarith [ht.2]]),
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0.27:ℝ) ≤ 1)
        (f := (windows (fun _ _ ↦ 0.73)).accept j v)
        (g := fun _ ↦ (1:ℝ)) (fun t ht ↦ by simp [windows, show ¬t < 1-0.73 by linarith [ht.1]])]
    norm_num
  change 0.995 * 0.73 ≤ ∫ t in (0:ℝ)..1, pick I a j v t
  rw [← he, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (((a.reg j v).int _ _).const_mul _)
    ((reg_pick I a j v).int _ _) fun t ht ↦ ?_
  rw [pick, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (h.trans (stock_antiOn I a _ ht ⟨zero_le_one, le_rfl⟩ ht.2)) (a.bounds j v t).1

theorem named_other (h : 0.995 ≤ stock I (named I w j) (univ.erase j) 1)
    {i : Fin n} (hi : i ≠ j) (v : ℝ) :
    0.995 * 0.73 * winner I w i v ≤ select I (named I w j) i v := by
  let a := named I w j
  have hv := (winner_mem I w i v).1
  have he := mul_le_mul_of_nonneg_left (named_time I w j) (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 0.995) hv)
  rw [← intervalIntegral.integral_const_mul] at he
  rw [mul_right_comm (0.995:ℝ)]
  refine he.trans (intervalIntegral.integral_mono_on zero_le_one
    (((cont_survive I a j).intervalIntegrable _ _).const_mul _) ((reg_pick I a i v).int _ _) ?_)
  intro t ht
  have hs := h.trans (stock_antiOn I a _ ht ⟨zero_le_one, le_rfl⟩ ht.2)
  have hu := (stock_sub I a univ (subset_univ (univ.erase i)) ht)
  rw [← stock_erase I a univ (mem_univ j)] at hu
  have hm := mul_le_mul_of_nonneg_left hs ((sub_nonneg.mpr ht.2).trans (survive_mem I a j ht.1).1)
  change 0.995 * winner I w i v * survive I a j t ≤ pick I a i v t
  rw [pick, show a.accept i v t = winner I w i v by simp [a, named, hi]]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (hm.trans hu) hv)

theorem payment_le (a : Rule n) : payment I a ≤ online I := by
  exact sub_nonneg.mp (regret_nn I a)

theorem winner_value (hw : amount I (fun i v ↦ choiceProb I w i v * v) = prophet I) :
    prophet I - 0.0001 ≤ amount I (fun i v ↦ winner I w i v * v) := by
  have he : amount I (fun i v ↦ choiceProb I w i v * v) ≤
      amount I (fun i v ↦ 0.0001 * choiceProb I w i v + winner I w i v * v) := by
    refine amount_mono I fun i v _ ↦ ?_
    have hp := (choiceProb_mem I w i v).1
    unfold winner
    split
    · exact le_add_of_nonneg_left (mul_nonneg (by norm_num) hp)
    · rw [zero_mul, add_zero, mul_comm (0.0001:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) hp
  rw [hw, amount_add, amount_mul, show amount I (choiceProb I w) = 1 from choice_total I w] at he
  linarith

theorem named_bound (h : ∑ i ∈ univ.erase j, (I i).mean (winner I w i) ≤ 0.005)
    (hw : amount I (fun i v ↦ choiceProb I w i v * v) = prophet I) :
    0.995 * 0.73 * (prophet I - 0.0001) ≤ online I := by
  have he := named_others I w j h
  refine le_trans (mul_le_mul_of_nonneg_left (winner_value I w hw) (by norm_num)) ?_
  refine le_trans ?_ (payment_le I (named I w j))
  rw [← amount_mul]
  refine amount_mono I fun i v hv ↦ ?_
  have hl : 0.995 * 0.73 * winner I w i v ≤ select I (named I w j) i v := by
    by_cases hi : i = j
    · subst i
      exact (mul_le_of_le_one_right (by norm_num)
        ((winner_mem I w j v).2.trans (hit_mem _ _).2)).trans (named_self I w j he v)
    exact named_other I w j he hi v
  rw [← mul_assoc, mul_comm v]
  exact mul_le_mul_of_nonneg_right hl ((I i).value_nonneg v hv)

theorem no_heavy (hn : 0 < n) (ht : Tight I) (hr : ∑ i, rate I 0.04 i ≤ 4000)
    (m : Mix (Rule n)) (hm : Credited I w m) (a : Rule n) (ha : Selected I a)
    (i : Fin n) : rate I 0.0001 i < 0.001 := by
  by_contra! hi
  obtain ⟨j, hj⟩ := one_dominant I w hn ⟨i,hi⟩
    (fun _ h ↦ scarce_bound I a w ht hr ha m hm h)
  have he := named_bound I w j hj hm.optimal
  rw [ht.norm] at he
  linarith [cap I ht]

end ProphetSeparation.Window
