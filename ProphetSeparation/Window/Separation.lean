module

public import ProphetSeparation.Window.Insertion
public import ProphetSeparation.Window.Marginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From one regular seed to a restriction on medium offers

A label with enough mass at nonnegligible prices creates the two
opposing continuations for all other identities. The resulting
exclusion is uniform in the number of types.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n)

/-- Conditions needed from the seed chosen for the final comparison. -/
structure Prepared : Prop where
  survival : 0.1 ≤ stock I a univ 1
  small : regret I a ≤ budget
  late : tailPay I a univ deadline ≤ 1 / 10^10
  early_pass : ∀ i, 1 / 10^14 ≤ gone I a i early

variable {i j : Fin n} {t : ℝ}

theorem mean_ge (hj : 0.001 ≤ rate I 0.0001 j) :
    1/10^7 ≤ (I j).mean id := by
  have hh : (I j).mean (fun v ↦ 0.0001 * hit 0.0001 v) ≤ (I j).mean id := by
    refine mean_mono _ fun v hv ↦ ?_
    rw [hit, id_eq]
    split
    · simpa
    · simpa using (I j).value_nonneg v hv
  have he : (I j).mean (fun v ↦ 0.0001 * hit 0.0001 v) = 0.0001 * rate I 0.0001 j := by
    simp only [Law.mean, rate, mul_sum, mul_left_comm (0.0001 : ℝ)]
  rw [he] at hh
  linarith

theorem tiny_gap (h : Prepared I a) (hne : j ≠ i) (ht : t ∈ band) :
    gap I a (others i j) t ≤ 1 / 10^38 := by
  have hu := Set.Ico_subset_Icc_self (band_mem ht)
  have h₁ := reject_lower I a i ht (h.early_pass i)
  have h₂ := reject_lower I a j ht (h.early_pass j)
  have hp := mul_le_mul h₁ h₂ (by norm_num) (le_trans (by norm_num) h₁)
  have he := (mul_le_mul_of_nonneg_right hp (gap_nn I a (others i j) hu)).trans
    ((gap_two I a hne hu).trans h.small)
  unfold budget at he
  linarith

theorem separated (h : Prepared I a) (hne : j ≠ i) (hj : 0.001 ≤ rate I 0.0001 j)
    (ht : t ∈ band) : jump ≤ (1-t) * (present I a i j t - absent I a i j t) := by
  let U := others i j
  have hu := band_mem ht
  have hd := Set.Ico_subset_Icc_self deadline_mem
  have hl : tailPay I a U deadline ≤ 1 / 10^9 := by
    linarith only [tail_ratio I a U h.survival hd, h.late]
  have h₁ := insertion I a j (show j ∉ U from notMem_erase _ _) hu.1 ht.2 h.survival
  have h₂ : (1-t) * gap I a U t ≤ 1 / 10^38 :=
    (mul_le_of_le_one_left (gap_nn I a U (Set.Ico_subset_Icc_self hu))
      (sub_le_self _ hu.1)).trans (tiny_gap I a h hne ht)
  have h₃ : jump ≤ (1-t) * (total I a U (fun S ↦ value I (insert j S)) t -
      total I a U (value I) t) := by
    unfold gap at h₂
    unfold duration at h₁
    unfold jump
    linarith only [h₁, h₂, hl, mean_ge I hj]
  rw [total_live I a U _ hu, total_live I a U _ hu] at h₃
  apply le_of_mul_le_mul_left _ (stock_pos I a U hu)
  change _ ≤ _ * ((1-t) * (liveMean I a U _ t - liveMean I a U _ t))
  linarith only [h₃, mul_le_of_le_one_left jump_pos.le (stock_le_one I a U hu.1 hu.2.le)]

theorem prepared_split (h : Prepared I a) (hne : j ≠ i) (hj : 0.001 ≤ rate I 0.0001 j) :
    Split I a i j := by
  exact ⟨hne, h.survival, h.early_pass j,
    absent_price I a i j h.survival h.small h.late, fun _ ht ↦ separated I a h hne hj ht⟩

/-- Prices which would force a conflict with the distinguished label. -/
def middle (j i : Fin n) (v : ℝ) : ℝ :=
  if j ≠ i ∧ 0.0001 ≤ v ∧ v ≤ value I (univ.erase i) - 1/10^11 then 1 else 0

theorem excluded (h : Prepared I a) (ho : online I ≤ 1) (hj : 0.001 ≤ rate I 0.0001 j) :
    ∑ i, (I i).mean (middle I j i) < 0.0001 := by
  have hb (i) (v) : 1/10^59 * middle I j i v ≤ charge I a i v := by
    rw [middle]
    split
    · rename_i he
      rw [mul_one]
      exact unavoidable I a i j ho (prepared_split I a h he.1 hj) v he.2.1 he.2.2
    · rw [mul_zero]
      exact charge_nn I a i v
  have hh : (1 / 10^59 : ℝ) * ∑ i, (I i).mean (middle I j i) ≤ budget := by
    apply le_trans _ h.small
    rw [← sum_charge, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [Law.mean, mul_sum]
    refine sum_le_sum fun v hv ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb i v) ((I i).mass_nonneg v hv)
  unfold budget at hh
  linarith

end ProphetSeparation.Window
