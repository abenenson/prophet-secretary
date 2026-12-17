module

public import ProphetSeparation.Waiting.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Single deletions in the waiting game

The common power of remaining time lets us compare states of different sizes.
In `drops_net` the sum of losses is bounded by the net value, since deleting a
label never destroys the option to wait until expiry.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


variable {S T : Finset (Fin n)} {h : ℝ}

/-- Price of a state in which a specified label can only be passed. -/
def omitSum (S : Finset (Fin n)) (j : Fin n) (h : ℝ) :=
  net I d (S.erase j) h + ∑ i ∈ S.erase j, branch I d (S.erase j) i h


theorem omitSum_deriv {j : Fin n} (hj : j ∈ S) (u : ℝ) :
    HasDerivAt (fun y ↦ y * scaledNet I d (S.erase j) y)
      (u ^ (S.card - 1) * omitSum I d S j u) u := by
  convert (hasDerivAt_id' u).mul (scaledNet_deriv I d (S.erase j) u) using 1
  rw [one_mul, omitSum, mul_add, scaledNet, card_erase_of_mem hj]
  congr 1
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hp : 0 < S.card - 1 := by
    rw [← card_erase_of_mem hj]
    exact card_pos.mpr ⟨i, hi⟩
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp]

/-- Sums of deletion inequalities lift from the first-arrival branches
to the values by comparing primitives of the same degree. -/
private theorem compare (hT : T ⊆ S) (c b : ℝ)
    (hb : ∀ u, 0 ≤ u → c * ∑ i ∈ S, branch I d S i u ≤ b * ∑ j ∈ T, omitSum I d S j u)
    (hh : 0 < h) :
    c * net I d S h ≤ b * ∑ j ∈ T, net I d (S.erase j) h := by
  have hp : 0 < h := hh
  have he := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := h)
    (f := fun u ↦ c * scaledNet I d S u)
    (B := fun u ↦ b * ∑ j ∈ T, u * scaledNet I d (S.erase j) u)
    (continuous_const.mul (cont_scaledNet I d S)).continuousOn
    (fun u _ ↦ ((scaledNet_deriv I d S u).const_mul c).hasDerivWithinAt)
    (by simp [scaledNet_zero])
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_id'.mul
      (cont_scaledNet I d (S.erase j)))).continuousOn
    (fun u _ ↦ ((HasDerivAt.fun_sum fun j hj ↦
      omitSum_deriv I d (hT hj) u).const_mul b).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [← mul_sum, ← mul_sum, mul_left_comm c, mul_left_comm b]
      exact mul_le_mul_of_nonneg_left (hb u hu.1) (pow_nonneg hu.1 _))
    (show h ∈ Icc 0 h from ⟨hp.le, le_rfl⟩)
  apply le_of_mul_le_mul_left _ (pow_pos hp S.card)
  rw [mul_left_comm, mul_left_comm _ b, mul_sum]
  refine he.trans_eq (congrArg (b * ·) (sum_congr rfl fun j hj ↦ ?_))
  rw [scaledNet, ← mul_assoc, ← pow_succ', card_erase_add_one (hT hj)]

theorem net_zero_time (S : Finset (Fin n)) : net I d S 0 = Clock.value I S := by
  simpa only [val, mul_zero, add_zero] using val_zero_time I d S

theorem net_erase (j : Fin n) (hh : 0 ≤ h) (S : Finset (Fin n)) :
    net I d (S.erase j) h ≤ net I d S h := by
  rcases hh.eq_or_lt with rfl | hp
  · simp only [net_zero_time]
    exact Window.value_erase I S j
  induction S using Finset.strongInductionOn generalizing h with
  | _ S ih =>
    by_cases hj : j ∈ S
    · have he := compare I d (S := S) (T := {j}) (h := h)
        (singleton_subset_iff.mpr hj) (-1) (-1)
      simp only [sum_singleton, neg_one_mul, neg_le_neg_iff] at he
      have hx (u : ℝ) (hu : 0 ≤ u) : omitSum I d S j u ≤ ∑ i ∈ S, branch I d S i u := by
        rw [← add_sum_erase _ _ hj]
        refine add_le_add ?_ (sum_le_sum fun i hi ↦ ?_)
        · exact (Date.mean_const (I j) _).symm.le.trans
            (Date.mean_mono _ fun _ _ ↦ le_max_right _ _)
        unfold branch
        rw [erase_right_comm]
        refine Date.mean_mono _ fun x _ ↦ max_le_max_left _ ?_
        rcases hu.eq_or_lt with rfl | hu
        · rw [net_zero_time, net_zero_time]
          exact Window.value_erase I _ _
        exact ih _ (erase_ssubset (mem_erase.mp hi).2) hu.le hu
      exact he hx hp
    · rw [erase_eq_of_notMem hj]

theorem net_mono_set (hh : 0 ≤ h) (hst : S ⊆ T) : net I d S h ≤ net I d T h := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases hst.eq_or_ssubset with rfl | he
    · exact le_rfl
    obtain ⟨j, hj, hx⟩ := exists_of_ssubset he
    exact (ih _ (erase_ssubset hj) (subset_erase.mpr ⟨hst, hx⟩)).trans (net_erase I d j hh T)

/-- Keeping more labels pending can only improve continuation. -/
theorem val_mono_set (hh : 0 ≤ h) (hst : S ⊆ T) : val I d S h ≤ val I d T h := by
  exact add_le_add_left (net_mono_set I d hh hst) _

/-- A branch loses at most the decrease of its continuation. -/
theorem branch_change (S : Finset (Fin n)) (i j : Fin n) (hh : 0 ≤ h) :
    branch I d S i h - (net I d (S.erase i) h - net I d ((S.erase i).erase j) h)
      ≤ branch I d (S.erase j) i h := by
  rw [sub_le_iff_le_add, branch, branch, erase_right_comm (a := j) (b := i)]
  conv_rhs => rhs; rw [← Date.mean_const (I i)
    (net I d (S.erase i) h - net I d ((S.erase i).erase j) h)]
  rw [← Window.mean_add]
  refine Date.mean_mono _ fun x _ ↦ max_le ?_ ?_
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right
      (sub_nonneg.mpr (net_erase I d j hh _)))
  · linarith only [le_max_right (x - d*h) (net I d ((S.erase i).erase j) h)]

/-- The sum of losses from single deletions is at most the gain over expiry. -/
theorem drops_net (S : Finset (Fin n)) (hh : 0 ≤ h) :
    ∑ j ∈ S, (net I d S h - net I d (S.erase j) h) ≤ net I d S h := by
  induction S using Finset.strongInductionOn generalizing h with
  | _ S ih =>
    rcases hh.eq_or_lt with rfl | hp
    · simp only [net_zero_time]
      exact Window.drops I S
    have lower (u : ℝ) (hu : 0 ≤ u) :
        (S.card - 1 : ℝ) * ∑ i ∈ S, branch I d S i u ≤
        1 * ∑ j ∈ S, omitSum I d S j u := by
      have aux (i) (hi : i ∈ S) :
          (S.card - 1 : ℝ) * branch I d S i u - net I d (S.erase i) u ≤
            ∑ j ∈ S.erase i, branch I d (S.erase j) i u := by
        refine le_trans ?_ (sum_le_sum fun j _ ↦ branch_change I d S i j hu)
        have hc : ((S.erase i).card : ℝ) = S.card - 1 := by
          rw [eq_sub_iff_add_eq]
          exact_mod_cast card_erase_add_one hi
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
        exact sub_le_sub_left (ih _ (erase_ssubset hi) hu) _
      have ha := sum_le_sum aux
      have he : (∑ i ∈ S, ∑ j ∈ S.erase i, branch I d (S.erase j) i u) =
          ∑ j ∈ S, ∑ i ∈ S.erase j, branch I d (S.erase j) i u := by
        apply sum_comm'
        simp [and_left_comm, and_assoc, ne_comm]
      rw [he, sum_sub_distrib, ← mul_sum] at ha
      simp only [one_mul, omitSum, sum_add_distrib]
      linarith only [ha]
    have hc := compare I d (Subset.refl S) _ _ lower hp
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith only [hc]

theorem drops (S : Finset (Fin n)) (hh : 0 ≤ h) :
    ∑ j ∈ S, (val I d S h - val I d (S.erase j) h) ≤ val I d S h - d*h := by
  simp only [val, add_sub_add_right_eq_sub, add_sub_cancel_right]
  exact drops_net I d S hh

end ProphetSeparation.Wait
