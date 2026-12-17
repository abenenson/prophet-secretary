module

public import ProphetSeparation.Flags.Tested
public import ProphetSeparation.Flags.Prices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

/-- Bellman step on a single offer. -/
def T (L : Law) (x : ℝ) := L.mean fun v ↦ max v x

/-- The two comparisons use either the optimal decision or a prescribed
threshold. At continuation value equal to the threshold they agree. -/
def U (L : Law) (opt : Bool) (z x : ℝ) :=
  if opt then T L x else pay L z + pass L z * x

theorem fix (L : Law) (b : Bool) (z : ℝ) : U L b z z = T L z := by
  cases b <;> simp [U,max_pay,T]

theorem ganti (L : Law) : Antitone (gain L) := by
  intro x y h
  refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ (L.mass_nonneg _ hv)
  dsimp
  simp only [max_def]
  split_ifs <;> linarith

theorem T_eq (L : Law) (x : ℝ) : T L x = x + gain L x := max_gain L x

theorem T_mono (L : Law) : Monotone (T L) := by
  intro x y h
  exact sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (max_le_max le_rfl h) (L.mass_nonneg _ hv)

theorem T_ge (L : Law) (x : ℝ) : x ≤ T L x := by
  rw [T_eq]
  exact le_add_of_nonneg_right (sum_nonneg fun v hv ↦
    mul_nonneg (L.mass_nonneg _ hv) (sub_nonneg.mpr (le_max_right _ _)))

theorem U_lip (L : Law) (b : Bool) (z x : ℝ) : |U L b z x - T L z| ≤ |x-z| := by
  cases b with
  | true =>
    change |T L x - T L z| ≤ _
    rcases le_total x z with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (T_mono L h)),abs_of_nonpos (sub_nonpos.mpr h),T_eq,T_eq]
      linarith only [ganti L h]
    · rw [abs_of_nonneg (sub_nonneg.mpr (T_mono L h)),abs_of_nonneg (sub_nonneg.mpr h),T_eq,T_eq]
      linarith only [ganti L h]
  | false =>
    change |pay L z + pass L z * x - L.mean (fun v ↦ max v z)| ≤ _
    rw [← max_pay,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (pass_mem L z).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (pass_mem L z).2

theorem T_step (L : Law) {x y b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : b * (x-y) ≤ x) : b * (T L x - T L y) ≤ x := by
  rcases le_total x y with hxy|hxy
  · exact (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (T_mono L hxy))).trans hx
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hb) h
    rw [T_eq,T_eq]
    linarith only [ganti L hxy]

variable {n : ℕ} (I : Instance n)

def bestOf (S : Finset (Fin n)) := bellman I S.card S

theorem best_sum (S : Finset (Fin n)) :
    S.card * bestOf I S = ∑ i ∈ S, T (I i) (bestOf I (S.erase i)) := by
  by_cases he : S = ∅
  · simp [he]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he))
  unfold bestOf
  rw [hk,bellman,nextMean,hk,Nat.cast_succ,
    mul_div_cancel₀ _ (by positivity)]
  exact sum_congr rfl fun i hi ↦ by rw [card_erase_of_mem hi,hk]; rfl

theorem best_erase (S : Finset (Fin n)) (i : Fin n) :
    bestOf I (S.erase i) ≤ bestOf I S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hi : i ∈ S
    · have hp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
      apply le_of_mul_le_mul_left _ hp
      rw [best_sum,← add_sum_erase S _ hi]
      have he : (S.card:ℝ) = 1 + ((S.erase i).card:ℝ) := by
        rw [add_comm]; exact_mod_cast (card_erase_add_one hi).symm
      rw [he,add_mul,one_mul,best_sum]
      refine add_le_add (T_ge _ _) (sum_le_sum fun j hj ↦ T_mono _ ?_)
      rw [erase_right_comm]
      exact ih _ (erase_ssubset (mem_erase.mp hj).2)
    · rw [erase_eq_of_notMem hi]

/-- At the initial optimum, aggregate excess is bounded by the optimum.
This uses only the finite Bellman recursion. -/
theorem total_gain : ∑ i, gain (I i) (online I) ≤ online I := by
  have h (S : Finset (Fin n)) : ∑ i ∈ S, gain (I i) (bestOf I S) ≤ bestOf I S := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases he : S = ∅
      · simp [he,bestOf,bellman]
      apply le_of_mul_le_mul_left _ (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
        : 0 < (S.card:ℝ))
      rw [best_sum,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun i hi ↦ ?_
      rw [← add_sum_erase S (fun j ↦ gain (I j) _) hi,T_eq,add_comm]
      have hx := best_erase I S i
      exact add_le_add ((sum_le_sum fun j _ ↦ ganti (I j) hx).trans (ih _ (erase_ssubset hi)))
        (ganti (I i) hx)
  simpa [bestOf,online] using h univ

end ProphetSeparation.Online
