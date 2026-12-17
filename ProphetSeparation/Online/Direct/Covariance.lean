module

public import ProphetSeparation.PolyMemory.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-sided covariance on uniform samples

For two statistics, the second increasing, on a uniform fixed-size sample, a bound on
the change of the first under swaps controls their covariance by the sum
of the deletion costs of the second. The application takes the second
statistic to be an indicator for crossing a fixed threshold.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Direct

open Finset PolyMemory
open scoped BigOperators

variable {α : Type*}

/-- Covariance under a finite uniform law. -/
def cov (P : Finset α) (f g : α → ℝ) :=
  (𝔼 i ∈ P, f i * g i) - (𝔼 i ∈ P, f i) * (𝔼 i ∈ P, g i)

private theorem cov_pair {P : Finset α} (hp : P.Nonempty) {f g a : α → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hf : ∀ i ∈ P, ∀ j ∈ P, f i - f j ≤ d)
    (hg : ∀ i ∈ P, ∀ j ∈ P, g i - g j ≤ a i) :
    cov P f g ≤ d * 𝔼 i ∈ P, a i := by
  have h (i) (hi : i ∈ P) (j) (hj : j ∈ P) :
      (f i - f j) * (g i - g j) ≤ d * (a i + a j) := by
    have hai : 0 ≤ a i := by simpa using hg i hi i hi
    have haj : 0 ≤ a j := by simpa using hg j hj j hj
    rcases le_total (g j) (g i) with h|h
    · exact mul_le_mul (hf i hi j hj) ((hg i hi j hj).trans
        (le_add_of_nonneg_right haj)) (sub_nonneg.mpr h) hd
    · rw [← neg_mul_neg, neg_sub, neg_sub]
      exact mul_le_mul (hf j hj i hi) ((hg j hj i hi).trans
        (le_add_of_nonneg_left hai)) (sub_nonneg.mpr h) hd
  have hh := expect_le_expect (s := P) fun i hi ↦ expect_le_expect (h i hi)
  simp only [sub_mul, mul_sub, expect_sub_distrib, ← mul_expect, ← expect_mul,
    expect_add_distrib, expect_const hp] at hh
  unfold cov
  linarith

variable [DecidableEq α] {P : Finset α} {k : ℕ}
variable {f g : Finset α → ℝ} {d : ℝ}

private theorem tower (P : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    cov (P.powersetCard (k+1)) f g =
      (𝔼 i ∈ P, cov ((P.erase i).powersetCard k)
        (fun S ↦ f (insert i S)) (fun S ↦ g (insert i S))) +
      cov P (fun i ↦ 𝔼 S ∈ (P.erase i).powersetCard k, f (insert i S))
        (fun i ↦ 𝔼 S ∈ (P.erase i).powersetCard k, g (insert i S)) := by
  unfold cov
  rw [expect_sub_distrib, first_sample P k (fun S ↦ f S * g S),
    first_sample P k f, first_sample P k g]
  ring

/-- A swap bound on one statistic controls its covariance with a monotone statistic.
Only swaps on the sampled slice and deletions one level below it enter the bound. -/
theorem covariance (hk : k ≤ P.card) (hd : 0 ≤ d) (hg : Monotone g)
    (hf : ∀ S ∈ P.powersetCard k, ∀ i ∈ S, ∀ j ∈ P, j ∉ S →
      f S - f (insert j (S.erase i)) ≤ d) :
    cov (P.powersetCard k) f g ≤
      d * 𝔼 S ∈ P.powersetCard k, ∑ i ∈ S, (g S - g (S.erase i)) := by
  induction k generalizing P f g with
  | zero => simp [powersetCard_zero, cov]
  | succ k ih =>
    let Q := fun i ↦ (P.erase i).powersetCard k
    have aux (i) (hi : i ∈ P) :
        cov (Q i) (fun S ↦ f (insert i S)) (fun S ↦ g (insert i S)) ≤
        d * 𝔼 S ∈ Q i, ∑ j ∈ S, (g (insert i S) - g ((insert i S).erase j)) := by
      refine (ih (P := P.erase i) (g := fun S ↦ g (insert i S))
        (powersetCard_nonempty.mp (fiber_ne hk hi))
        (fun _ _ h ↦ hg (insert_subset_insert i h)) ?_).trans_eq ?_
      · intro S hS j hj l hl hn
        have hji := (mem_erase.mp ((mem_powersetCard.mp hS).1 hj)).1
        obtain ⟨hli, hlP⟩ := mem_erase.mp hl
        have hh := hf _ (insert_sample hi hS).2 j (mem_insert_of_mem hj) l hlP
          (by simp [hli, hn])
        simpa only [erase_insert_of_ne hji.symm, insert_comm l i] using hh
      · congr 1
        refine expect_congr rfl fun S hS ↦ sum_congr rfl fun j hj ↦ ?_
        have hji := (mem_erase.mp ((mem_powersetCard.mp hS).1 hj)).1
        rw [erase_insert_of_ne hji.symm]
    have match_pair (i) (hi : i ∈ P) (j) (hj : j ∈ P) (S) (hS : S ∈ Q i) :
        f (insert i S) - f (insert j (move i j S)) ≤ d ∧
        g S ≤ g (insert j (move i j S)) := by
      obtain ⟨hn, hs⟩ := insert_sample hi hS
      by_cases h : j ∈ insert i S
      · have eq : insert j (move i j S) = insert i S := by
          rcases mem_insert.mp h with rfl | hj'
          · simp [move, hn]
          · rw [move, ite_eq_left hj', insert_comm, insert_erase hj']
        rw [eq, sub_self]
        exact ⟨hd, hg (subset_insert ..)⟩
      · rw [move, ite_eq_right (show j ∉ S from fun hz ↦ h (mem_insert_of_mem hz))]
        exact ⟨by simpa only [erase_insert hn] using hf _ hs i (mem_insert_self ..) j hj h,
          hg (subset_insert ..)⟩
    have first :
        cov P (fun i ↦ 𝔼 S ∈ Q i, f (insert i S)) (fun i ↦ 𝔼 S ∈ Q i, g (insert i S)) ≤
          d * 𝔼 i ∈ P, 𝔼 S ∈ Q i, (g (insert i S) - g S) := by
      apply cov_pair (card_pos.mp (by omega)) hd
      · intro i hi j hj
        unfold Q
        rw [transport hi hj (fun S ↦ f (insert j S)), ← expect_sub_distrib]
        exact (expect_le_expect fun S hs ↦ (match_pair i hi j hj S hs).1).trans_eq
          (expect_const (fiber_ne hk hi) _)
      · intro i hi j hj
        unfold Q
        rw [transport hi hj (fun S ↦ g (insert j S)), ← expect_sub_distrib]
        exact expect_le_expect fun S hs ↦ sub_le_sub_left (match_pair i hi j hj S hs).2 _
    rw [tower]
    refine (add_le_add (expect_le_expect aux) first).trans_eq ?_
    rw [← mul_expect, ← mul_add, ← expect_add_distrib,
      ← first_sample P k (fun S ↦ ∑ i ∈ S, (g S - g (S.erase i)))]
    congr 1
    refine expect_congr rfl fun i hi ↦ ?_
    rw [← expect_add_distrib]
    exact expect_congr rfl fun S hs ↦ by
      have hn := (insert_sample hi hs).1
      rw [sum_insert hn, erase_insert hn, add_comm]

end ProphetSeparation.Online.Direct
