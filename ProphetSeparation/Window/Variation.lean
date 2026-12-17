module

public import ProphetSeparation.Window.Omission
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variation of conditional subset averages

The conditional average is the ratio of an unnormalized total to
the probability of survival. Each coordinate contributes a multiple
of the loss on deleting it. The coefficient lies between zero and
the survival probability.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date Clock
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (U : Finset (Fin n))
variable (f : Finset (Fin n) → ℝ) {t : ℝ}

theorem stock_pos (ht : t ∈ Ico (0 : ℝ) 1) : 0 < stock I a U t := by
  exact prod_pos fun i _ ↦ (sub_pos.mpr ht.2).trans_le (survive_mem I a i ht.1).1

theorem stock_le_one (ht : 0 ≤ t) (ht' : t ≤ 1) : stock I a U t ≤ 1 := by
  exact prod_le_one₀ (fun i _ ↦ (sub_nonneg.mpr ht').trans (survive_mem I a i ht).1)
    (fun i _ ↦ (survive_mem I a i ht).2)

theorem stock_erase {i : Fin n} (hi : i ∈ U) (t : ℝ) :
    survive I a i t * stock I a (U.erase i) t = stock I a U t := by
  exact mul_prod_erase U (fun j ↦ survive I a j t) hi

theorem stock_zero : stock I a U 0 = 1 := by
  simp [stock, survive_eq, gone_zero]

theorem stock_antiOn : AntitoneOn (stock I a U) (Icc (0 : ℝ) 1) := by
  exact fun _ _ _ ht h ↦ prod_le_prod₀
    (fun i _ ↦ (sub_nonneg.mpr ht.2).trans (survive_mem I a i ht.1).1)
    (fun i _ ↦ survive_anti I a i h)

theorem stock_sub {T : Finset (Fin n)} (h : T ⊆ U) (ht : t ∈ Icc (0 : ℝ) 1) :
    stock I a U t ≤ stock I a T t := by
  rw [stock, ← prod_sdiff h]
  exact mul_le_of_le_one_left (stock_nn I a T ht) (stock_le_one I a _ ht.1 ht.2)

def drift (i : Fin n) (t : ℝ) :=
  pass I a i t * total I a (U.erase i) f t -
    total I a (U.erase i) (fun S ↦ f (insert i S)) t

theorem drift_deriv (t : ℝ) :
    HasDerivWithinAt (total I a U f) (∑ i ∈ U, drift I a U f i t) (Ici t) t := by
  convert total_deriv I a U f t using 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [drift, total, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm (pass I a i t)]

theorem stock_drift (t : ℝ) :
    HasDerivWithinAt (stock I a U) (∑ i ∈ U, drift I a U (fun _ ↦ 1) i t) (Ici t) t := by
  have h : total I a U (fun _ ↦ 1) = stock I a U := by
    ext u
    rw [total_const, mul_one]
  rw [← h]
  exact drift_deriv I a U _ t

def changeOn (i : Fin n) (t : ℝ) :=
  total I a (U.erase i) (fun S ↦ f (insert i S)) t - total I a (U.erase i) f t

/-- A chance-weighted sum of losses on deleting each outstanding label. -/
theorem weighted_drops (t : ℝ) :
    (1-t) * ∑ i ∈ U, changeOn I a U f i t =
      total I a U (fun S ↦ ∑ i ∈ S, (f S - f (S.erase i))) t := by
  have he (i : Fin n) : changeOn I a U f i t =
      total I a (U.erase i) (fun S ↦ f (insert i S) - f S) t := by
    simp only [changeOn, total, mul_sub, sum_sub_distrib]
  simp_rw [he]
  rw [← expose, total, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hc : S.card = S.card - 1 + 1 := (Nat.sub_add_cancel (card_pos.mpr ⟨i, hi⟩)).symm
  rw [mass, insert_erase hi]
  conv_rhs => lhs; lhs; rw [hc, pow_succ]
  ring

def speed (i : Fin n) (t : ℝ) :=
  stock I a U t * drift I a U f i t -
    total I a U f t * drift I a U (fun _ ↦ 1) i t

theorem speed_bounds (hm : Monotone f) (ht : t ∈ Icc (0 : ℝ) 1)
    (i : Fin n) (hi : i ∈ U) :
    speed I a U f i t ∈ Icc (-(stock I a U t * changeOn I a U f i t)) 0 := by
  have h := total_insert I a (notMem_erase i U) f t
  rw [insert_erase hi] at h
  have he : speed I a U f i t =
      -((gone I a i t + (1-t) * pass I a i t) * stock I a (U.erase i) t *
        changeOn I a U f i t) := by
    unfold speed drift changeOn
    rw [total_const, h, ← stock_erase I a U hi, survive_eq]
    ring
  have hn : 0 ≤ changeOn I a U f i t :=
    sub_nonneg.mpr (total_mono I a _ f ht fun S _ ↦ hm (subset_insert _ _))
  have hl := sub_nonneg.mpr ht.2
  have hp := stock_nn I a (U.erase i) ht
  rw [he]
  constructor
  · apply neg_le_neg
    apply mul_le_mul_of_nonneg_right _ hn
    rw [← stock_erase I a U hi, survive_eq, add_comm (1-t)]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_of_le_one_right hl (pass_mem I a i t).2)) hp
  · exact neg_nonpos.mpr (mul_nonneg (mul_nonneg
      (add_nonneg (gone_mem I a i ht.1).1 (mul_nonneg hl (pass_mem I a i t).1)) hp) hn)

end ProphetSeparation.Window
