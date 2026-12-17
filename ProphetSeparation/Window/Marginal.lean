module

public import ProphetSeparation.Window.Subgames
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marginal value of high offers

The lower estimate is computed directly in the Bellman recursion.
Multiply the high-offer gain by a factor capped at one that reaches
zero at the small-offer cutoff. Loss of this factor over all possible
next arrivals is bounded by the total deletion loss. An additional
unit can be lost for each offer above the cutoff.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date Clock
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) {S T : Finset (Fin n)} {j : Fin n}

def hit (y v : ℝ) : ℝ := if y ≤ v then 1 else 0

def rate (y : ℝ) (i : Fin n) := (I i).mean (hit y)

def high (v : ℝ) : ℝ := if 0.8 < v then v else 0

def premium (i : Fin n) := (I i).mean high

theorem hit_mem (y v : ℝ) : hit y v ∈ Icc (0 : ℝ) 1 := by
  unfold hit
  split <;> norm_num

theorem rate_mem (y : ℝ) (i : Fin n) : rate I y i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mean_nn _ fun v _ ↦ (hit_mem _ v).1, ?_⟩
  exact le_trans (mean_mono (I i) (g := fun _ ↦ 1) fun v _ ↦ (hit_mem y v).2)
    (mean_const _ _).le

theorem premium_nn (i : Fin n) : 0 ≤ premium I i := by
  refine mean_nn _ fun v hv ↦ ?_
  unfold high
  split
  · exact (I i).value_nonneg v hv
  · exact le_rfl

theorem gain (hv : online I ≤ 0.7223) (hj : j ∉ S) :
    value I S + 0.09 * premium I j ≤ branch I (insert j S) j := by
  rw [branch, erase_insert hj]
  have he : value I S + 0.09 * premium I j =
      (I j).mean (fun v ↦ value I S + 0.09 * high v) := by
    conv_lhs => lhs; rw [← mean_const (I j) (value I S)]
    simp only [premium, Law.mean, mul_add, sum_add_distrib, mul_sum, mul_left_comm (0.09 : ℝ)]
  rw [he]
  refine mean_mono _ fun v _ ↦ ?_
  unfold high
  split
  · linarith [(value_le I S).trans hv, le_max_left v (value I S)]
  · simp

private def ramp (v : ℝ) := min 1 (25 * (v - 0.04))

private theorem step {a b c t : ℝ} (ht : 0 ≤ t) (hab : a ≤ b) (hac : a ≤ c)
    (he : a + t * ramp a ≤ b) (v : ℝ) :
    max v a + t * (ramp c - 25 * (c-a) - hit 0.04 v) ≤ max v b := by
  have h : ramp c - 25 * (c-a) ≤ ramp a := by
    apply le_min
    · linarith [show ramp c ≤ 1 from min_le_left _ _]
    · linarith [show ramp c ≤ 25 * (c-0.04) from min_le_right _ _]
  have hm := max_le_max_left v hab
  by_cases hi : 0.04 ≤ v
  · rw [hit, ite_eq_left hi]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht
      (by linarith [show ramp a ≤ 1 from min_le_left _ _]))).trans hm
  rw [hit, ite_eq_right hi, sub_zero]
  rcases le_or_gt v a with ha | ha
  · rw [max_eq_right ha]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h ht)).trans
      (he.trans (le_max_right _ _))
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht
      (by linarith [show ramp a ≤ 25 * (a-0.04) from min_le_right _ _]))).trans hm

private theorem marginal_aux (hv : online I ≤ 0.7223) (hr : ∑ i, rate I 0.04 i ≤ 4000)
    (hj : j ∉ S) :
    value I S + 0.000005 * premium I j * ramp (value I S) ≤ value I (insert j S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let t := 0.000005 * premium I j
    have ht : 0 ≤ t := mul_nonneg (by norm_num) (premium_nn _ _)
    let f (i : Fin n) := ramp (value I S) - 25 * (value I S - value I (S.erase i))
      - rate I 0.04 i
    have hb (i) (hi : i ∈ S) :
        branch I S i + t * f i ≤ branch I (insert j S) i := by
      have hji : i ≠ j := ne_of_mem_of_not_mem hi hj
      rw [branch, branch, erase_insert_of_ne hji.symm]
      let g (v : ℝ) := ramp (value I S) - 25 * (value I S - value I (S.erase i))
        - hit 0.04 v
      have h : (I i).mean (fun v ↦ max v (value I (S.erase i)) + t * g v) =
          (I i).mean (fun v ↦ max v (value I (S.erase i))) + t * f i := by
        have hd : (I i).mean g = f i := by
          unfold g f rate
          conv_rhs => lhs; rw [← mean_const (I i) (ramp (value I S) - 25 * (value I S - value I (S.erase i)))]
          simp only [Law.mean, mul_sub, sum_sub_distrib]
        rw [← hd]
        simp only [Law.mean, mul_add, sum_add_distrib, mul_sum, mul_left_comm t]
      rw [← h]
      exact mean_mono _ fun v _ ↦ step ht (value_mono I (subset_insert _ _))
        (value_erase _ _ _) (ih _ (erase_ssubset hi) (notMem_mono (erase_subset _ _) hj)) v
    have hd : ∑ i ∈ S, rate I 0.04 i ≤ 4000 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ ↦ (rate_mem I 0.04 i).1).trans hr
    have he : ((S.card : ℝ) + 1) * ramp (value I S) ≤ 4026 + ∑ i ∈ S, f i := by
      unfold f
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      linarith [drops I S, value_le I S, show ramp (value I S) ≤ 1 from min_le_left _ _]
    have hb' := add_le_add (gain I hv hj) (sum_le_sum hb)
    rw [← sum_insert hj, branch_sum, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      sum_add_distrib, branch_sum, ← mul_sum] at hb'
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < S.card + 1 by positivity)
    have hge : t * 4026 ≤ 0.09 * premium I j := by unfold t; linarith [premium_nn I j]
    change _ * (value I S + t * _) ≤ _
    linarith only [hb', hge, mul_le_mul_of_nonneg_left he ht]

theorem marginal (hv : online I ≤ 0.7223) (hr : ∑ i, rate I 0.04 i ≤ 4000)
    (hj : j ∉ S) (h : 0.08 ≤ value I S) :
    value I S + 0.000005 * premium I j ≤ value I (insert j S) := by
  have he : ramp (value I S) = 1 := min_eq_left (by linarith)
  simpa only [he, mul_one] using marginal_aux I hv hr hj

theorem missing (hv : online I ≤ 0.7223) (hr : ∑ i, rate I 0.04 i ≤ 4000)
    (hp : ∑ j, premium I j ≤ 11) (hst : S ⊆ T) (ht : 0.13 ≤ value I T) :
    0.000005 * ∑ j ∈ T \ S, premium I j ≤ value I T - value I S := by
  by_cases hs : 0.08 ≤ value I S
  · suffices ∀ U, S ⊆ U → value I S + 0.000005 * ∑ j ∈ U \ S, premium I j ≤ value I U by
      linarith [this T hst]
    intro U hu
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      rcases hu.eq_or_ssubset with rfl | he
      · simp
      obtain ⟨i, hi, hi'⟩ := exists_of_ssubset he
      have h := subset_erase.mpr ⟨hu, hi'⟩
      have hw := marginal I hv hr (notMem_erase i U) (hs.trans (value_mono I h))
      rw [insert_erase hi] at hw
      rw [← add_sum_erase _ _ (mem_sdiff.mpr ⟨hi,hi'⟩),
        show (U \ S).erase i = U.erase i \ S by ext; simp; tauto]
      linarith [ih _ (erase_ssubset hi) h]
  have he : ∑ j ∈ T \ S, premium I j ≤ 11 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ premium_nn I j).trans hp
  linarith

end ProphetSeparation.Window
