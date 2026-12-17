module

public import ProphetSeparation.Window.Rejection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Few low-score types away from a substantial label

Split these types according to their position relative to the price
cutoff. A type on either side is expensive, on a fixed seed or in
the average over seeds. At most one label has too little outside
high-offer mass for the comparison.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (w : Selector n)

/-- Indicator of a sufficiently valuable type outside `j` whose conditional
winning probability is at most 0.999. -/
def scarce (j i : Fin n) (v : ℝ) : ℝ :=
  if j ≠ i ∧ 0.0001 ≤ v ∧ choiceProb I w i v ≤ 0.999 then 1 else 0

def exceptional (i : Fin n) : ℝ :=
  if (∑ k ∈ univ.erase i, premium I k) < 0.1 then rate I 0.0001 i else 0

theorem exceptional_sum (ht : Tight I) (h : Selected I a) :
    ∑ i, exceptional I i ≤ 0.0001 := by
  by_cases he : ∃ i, (∑ k ∈ univ.erase i, premium I k) < 0.1
  · obtain ⟨i, hi⟩ := he
    have hp := premium_ge I ht ((Nat.zero_le i.val).trans_lt i.isLt)
    rw [← add_sum_erase _ _ (mem_univ i)] at hp
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · rw [exceptional, ite_eq_left hi]
      exact le_of_not_gt fun hx ↦ hi.not_ge (outside_high I a i ht h hx.le)
    intro k _ hki
    have hk : premium I i ≤ ∑ r ∈ univ.erase k, premium I r :=
      single_le_sum (f := premium I) (fun r _ ↦ premium_nn I r)
        (mem_erase.mpr ⟨Ne.symm hki, mem_univ i⟩)
    rw [exceptional, ite_eq_right (by linarith)]
  push Not at he
  have hz : ∀ i, exceptional I i = 0 := fun i ↦ ite_eq_right (not_lt.mpr (he i))
  norm_num [hz]

theorem scarce_bound (ht : Tight I) (hr : ∑ i, rate I 0.04 i ≤ 4000)
    (h : Selected I a) (m : Mix (Rule n)) (hm : Credited I w m)
    {j : Fin n} (hj : 0.001 ≤ rate I 0.0001 j) :
    amount I (scarce I w j) < 0.001 := by
  let D (i : Fin n) (v : ℝ) := m.avg (fun e ↦ charge I e i v)
  have hn (i v) : 0 ≤ D i v := m.avg_nn fun e ↦ charge_nn I e i v
  have hc : amount I D ≤ 2 * epsilon := by
    have he := avg_amount m I (fun e ↦ charge I e)
    have hh : ∀ e, amount I (charge I e) = regret I e := fun e ↦ sum_charge I e
    simp only [hh] at he
    exact he.ge.trans (avg_regret I w m hm ht)
  have hb (i : Fin n) : (I i).mean (scarce I w j i) ≤
      (I i).mean (middle I j i) + 10^15 * (I i).mean (D i) + exceptional I i := by
    have h₀ : 0 ≤ (I i).mean (middle I j i) := by
      refine mean_nn _ fun _ _ ↦ ?_
      unfold middle
      split <;> norm_num
    have h₁ := mean_nn (I i) (f := D i) fun v _ ↦ hn i v
    unfold exceptional
    split
    · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg h₀ (mul_nonneg (by norm_num) h₁)))
      refine mean_mono _ fun v _ ↦ ?_
      unfold scarce hit
      split_ifs <;> grind
    · rename_i hh
      rw [add_zero, ← mean_mul, ← mean_add]
      refine mean_mono _ fun v _ ↦ ?_
      rw [scarce, middle]
      have he := hn i v
      split
      · rename_i hs
        split
        · linarith
        · rename_i hne
          have hv : cutoff I i ≤ v := by unfold cutoff; grind
          have hh' : 1/10^15 ≤ D i v :=
            costly I i v w m ht hr hm (le_of_not_gt hh) hs.2.2 hv
          linarith
      · split <;> linarith
  have hu := sum_le_sum (s := univ) fun i _ ↦ hb i
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hu
  have hm' := excluded I a (prepare I a ht hr h) ((cap I ht).trans (by norm_num)) hj
  unfold amount epsilon at hc
  unfold amount
  linarith only [hu,hc,hm',exceptional_sum I a ht h]

end ProphetSeparation.Window
