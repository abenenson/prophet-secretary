module

public import ProphetSeparation.Window.TwoHistories
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Payment on a surviving subfamily

Keeping only a subfamily removes factors from the survival product.
At dates after a reference time, the omitted factors times survival
at that time have product at least the original expiry probability.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date Clock
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (U : Finset (Fin n)) {t s : ℝ}

theorem density_nn (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ density I a U t := by
  exact sum_nonneg fun i _ ↦ mul_nonneg (price_nn _ _ _ _) (stock_nn _ _ _ ht)

theorem tail_nn (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ tailPay I a U t := by
  exact intervalIntegral.integral_nonneg ht.2 fun _ hu ↦ density_nn I a U ⟨ht.1.trans hu.1, hu.2⟩

theorem omit_density (ht : t ∈ Icc (0 : ℝ) 1) :
    stock I a (univ \ U) t * density I a U t ≤ density I a univ t := by
  unfold density
  rw [mul_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun i _ _ ↦ mul_nonneg (price_nn I a i t) (stock_nn I a _ ht)))
  refine sum_congr rfl fun i hi ↦ ?_
  have he : stock I a (univ \ U) t * stock I a (U.erase i) t =
      stock I a (univ.erase i) t := by
    rw [show univ \ U = (univ.erase i) \ (U.erase i) by ext; simp; grind]
    exact prod_sdiff (erase_subset_erase _ (subset_univ U))
  rw [mul_left_comm, he]

theorem expiry_tail (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    stock I a univ 1 * tailPay I a U t ≤ stock I a U s * tailPay I a univ t := by
  have hst' := hs.trans hst
  have hp : stock I a univ 1 = stock I a U 1 * stock I a (univ \ U) 1 := by
    rw [mul_comm]
    exact (prod_sdiff (subset_univ U)).symm
  rw [hp, mul_assoc]
  refine mul_le_mul (stock_antiOn I a U ⟨hs,hst.trans ht⟩ ⟨zero_le_one,le_rfl⟩
    (hst.trans ht)) ?_ (mul_nonneg (stock_nn _ _ _ ⟨zero_le_one, le_rfl⟩)
      (tail_nn _ _ _ ⟨hst',ht⟩)) (stock_nn _ _ _ ⟨hs,hst.trans ht⟩)
  unfold tailPay
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht
    (((reg_density I a U).int _ _).const_mul _) ((reg_density I a univ).int _ _) fun u hu ↦ ?_
  have h : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hst'.trans hu.1, hu.2⟩
  exact (mul_le_mul_of_nonneg_right (stock_antiOn I a _ h ⟨zero_le_one,le_rfl⟩ hu.2)
    (density_nn I a U h)).trans (omit_density I a U h)

theorem tail_ratio (hp : 0.1 ≤ stock I a univ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    tailPay I a U t ≤ 10 * tailPay I a univ t := by
  have he := expiry_tail I a U le_rfl ht.1 ht.2
  rw [stock_zero, one_mul] at he
  linarith [mul_le_mul_of_nonneg_right hp (tail_nn I a U ht)]

theorem deadline_mem : deadline ∈ Ico (0 : ℝ) 1 := by
  exact band_mem ⟨early_le, le_rfl⟩

theorem deadline_price (i : Fin n) (hp : 0.1 ≤ stock I a univ 1)
    (hr : regret I a ≤ budget) (hl : tailPay I a univ deadline ≤ 1 / 10^10) :
    liveMean I a (univ.erase i) (value I) deadline ≤ 2 / 10^9 := by
  let U := univ.erase i
  have hd := Set.Ico_subset_Icc_self deadline_mem
  have hs := survival_lower I a hp U hd
  have hg : 0.09 ≤ gone I a i deadline := by
    have h := survival_lower I a hp {i} hd
    rw [stock, prod_singleton, survive_eq] at h
    unfold deadline duration at h ⊢
    linarith
  have he := (mul_le_mul_of_nonneg_right hg (gap_nn I a U hd)).trans
    ((gap_one I a i hd).trans hr)
  have hv := expiry_tail I a U hd.1 le_rfl hd.2
  have ht := (mul_le_mul_of_nonneg_right hp (tail_nn I a U hd)).trans
    (hv.trans (mul_le_mul_of_nonneg_left hl (stock_nn _ _ _ hd)))
  apply (div_le_iff₀ (stock_pos I a U deadline_mem)).mpr
  unfold gap budget at he
  linarith only [he, ht, hs]

theorem absent_price (i j : Fin n) (hp : 0.1 ≤ stock I a univ 1)
    (hr : regret I a ≤ budget) (hl : tailPay I a univ deadline ≤ 1 / 10^10) :
    absent I a i j deadline ≤ 2 / 10^9 := by
  have h := live_mono I a (others i j) (value I) (g := fun S ↦ value I (insert j S))
    (Set.Ico_subset_Icc_self deadline_mem) (fun _ _ ↦ value_mono I (subset_insert _ _))
  by_cases he : i = j
  · subst j
    simpa [absent, others] using deadline_price I a i hp hr hl
  let V := others i j
  have hj : j ∉ V := notMem_erase _ _
  have hU : insert j V = univ.erase i := insert_erase (mem_erase.mpr ⟨Ne.symm he, mem_univ _⟩)
  refine le_trans ?_ (deadline_price I a i hp hr hl)
  rw [← hU]
  apply (le_div_iff₀ (stock_pos I a _ deadline_mem)).mpr
  rw [total_insert I a hj, total_live I a V _ deadline_mem, total_live I a V _ deadline_mem]
  have hs : stock I a (insert j V) deadline =
      (1-deadline+gone I a j deadline) * stock I a V deadline := by
    rw [stock, prod_insert hj, survive_eq]; rfl
  rw [hs]
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg
    (sub_nonneg.mpr deadline_mem.2.le) (stock_pos I a V deadline_mem).le)
  change liveMean I a V (value I) _ * _ ≤ _
  dsimp only [V] at *
  linarith only [h']

end ProphetSeparation.Window
