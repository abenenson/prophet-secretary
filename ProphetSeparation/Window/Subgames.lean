module

public import ProphetSeparation.Date.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Value of a subgame

Deletion can only lower the Bellman value. Summing over all single
deletions costs at most the current value. Both properties follow from
the same recursion, without simulating unobserved arrivals.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date Clock
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) {S T : Finset (Fin n)}

theorem value_nn (S : Finset (Fin n)) : 0 ≤ value I S := by
  exact bellman_nonneg I _ _

@[simp] theorem value_univ : value I univ = online I := by
  simp [value, online]

@[simp] theorem value_empty : value I ∅ = 0 := by
  rfl

theorem branch_ge (S : Finset (Fin n)) (i : Fin n) :
    value I (S.erase i) ≤ branch I S i := by
  exact (mean_const (I i) _).symm.le.trans (mean_mono _ fun _ _ ↦ le_max_right _ _)

theorem value_erase (S : Finset (Fin n)) (i : Fin n) :
    value I (S.erase i) ≤ value I S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hi : i ∈ S
    · have hp : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
      apply le_of_mul_le_mul_left _ hp
      rw [← branch_sum, ← add_sum_erase _ _ hi, ← card_erase_add_one hi]
      push_cast
      rw [add_mul, one_mul, add_comm, ← branch_sum]
      refine add_le_add (branch_ge I S i) (sum_le_sum fun j hj ↦ ?_)
      apply mean_mono
      intro v _
      rw [erase_right_comm]
      exact max_le_max_left _ (ih _ (erase_ssubset (mem_erase.mp hj).2))
    · rw [erase_eq_of_notMem hi]

theorem value_mono (h : S ⊆ T) : value I S ≤ value I T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases h.eq_or_ssubset with rfl | he
    · exact le_rfl
    obtain ⟨i, hi, hi'⟩ := exists_of_ssubset he
    exact (ih _ (erase_ssubset hi) (subset_erase.mpr ⟨h, hi'⟩)).trans (value_erase I T i)

theorem value_le (S : Finset (Fin n)) : value I S ≤ online I := by
  simpa using value_mono I (subset_univ S)

theorem branch_change (S : Finset (Fin n)) (i j : Fin n) :
    branch I S i - (value I (S.erase i) - value I ((S.erase i).erase j))
      ≤ branch I (S.erase j) i := by
  rw [sub_le_iff_le_add, branch, branch]
  let d := value I (S.erase i) - value I ((S.erase i).erase j)
  have he (f : ℝ → ℝ) : (I i).mean f + d = (I i).mean (fun v ↦ f v + d) := by
    conv_lhs => rhs; rw [← mean_const (I i) d]
    simp only [Law.mean, mul_add, sum_add_distrib]
  rw [he]
  refine mean_mono _ fun v _ ↦ ?_
  rw [erase_right_comm]
  have hd : 0 ≤ d := sub_nonneg.mpr (value_erase _ _ _)
  apply max_le
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right hd)
  · unfold d
    linarith [le_max_right v (value I ((S.erase i).erase j))]

theorem drops (S : Finset (Fin n)) :
    ∑ j ∈ S, (value I S - value I (S.erase j)) ≤ value I S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    have hp : (0 : ℝ) < S.card := Nat.cast_pos.mpr hs.card_pos
    have hc (i) (hi : i ∈ S) : ((S.erase i).card : ℝ) = S.card - 1 := by
      have h := congrArg Nat.cast (card_erase_add_one hi) (α := ℕ) (β := ℝ)
      push_cast at h
      linarith
    have hb (i) (hi : i ∈ S) :
        (S.card - 1 : ℝ) * branch I S i - value I (S.erase i) ≤
          ∑ j ∈ S.erase i, branch I (S.erase j) i := by
      refine le_trans ?_ (sum_le_sum fun j _ ↦ branch_change I S i j)
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc i hi]
      exact sub_le_sub_left (ih _ (erase_ssubset hi)) _
    have ha := sum_le_sum hb
    have he : (∑ i ∈ S, ∑ j ∈ S.erase i, branch I (S.erase j) i) =
        ∑ j ∈ S, ∑ i ∈ S.erase j, branch I (S.erase j) i := by
      apply sum_comm'
      simp [and_left_comm, and_assoc, ne_comm]
    rw [he, sum_sub_distrib, ← mul_sum, branch_sum] at ha
    simp_rw [branch_sum] at ha
    rw [sum_congr rfl (fun j hj ↦ congrArg (· * value I (S.erase j)) (hc j hj)), ← mul_sum] at ha
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    apply le_of_mul_le_mul_left _ hp
    linarith

end ProphetSeparation.Window
