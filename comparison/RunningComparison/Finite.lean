module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ProphetSeparation.Embedding
public import RunningComparison.Input

/-!
# Finite prophet secretary values

The two models average over the same next offer. Matching the Bellman recursions
gives `secretary_eq` even for the empty family. The benchmark comparison needs a
nonempty family because the upstream maximum includes zero. Together these give
`sharp_le_adaptive` for the unrestricted constants.
-/

@[expose] public noncomputable section
namespace RunningComparison
open MeasureTheory Finset
open ProphetSeparation (c_adaptive)

variable {n : ℕ} (I : ProphetSeparation.General.Instance n)

/-- Finiteness of the expected maximum gives each label an integrable offer. -/
theorem offers (i : Fin n) : Offer (I.law i) := by
  exact ⟨I.prob i, I.nonneg i, ProphetSeparation.General.integrable_offer I i⟩

/-- On a nonempty family the zero floor does not affect the expected maximum. -/
theorem prophet_eq (hn : 0 < n) :
    prophet I.law = ProphetSeparation.General.prophet I := by
  apply integral_congr_ae
  filter_upwards [ProphetSeparation.General.ae_nonneg I] with x hx
  let i₀ : Fin n := ⟨0, hn⟩
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨i₀, mem_univ i₀⟩
  have hb : ∀ z ∈ insert (0 : ℝ) (Set.range x), z ≤ ProphetSeparation.best x := by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact (hx i₀).trans (ProphetSeparation.General.le_best x i₀)
    · exact ProphetSeparation.General.le_best x i
  apply le_antisymm (csSup_le ⟨0, Or.inl rfl⟩ hb)
  obtain ⟨i, _, he⟩ := exists_mem_eq_sup' hu x
  apply le_csSup ⟨_, hb⟩
  exact Or.inr ⟨i, by rw [ProphetSeparation.best, dite_eq_left hu, he]⟩

variable (M : FiniteModel)

/-- The cardinality of the pending set supplies exactly the recursion depth. -/
theorem bellman_eq (S : Finset (Fin n)) :
    M.bellman I.law S = ProphetSeparation.General.bellman I S.card S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [M.bellman_eq]
    by_cases he : S = ∅
    · simp [he, ProphetSeparation.General.bellman]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he))
    rw [hk, ProphetSeparation.General.bellman, ProphetSeparation.General.nextMean, hk]
    congr 1
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i _
    have hi := ih (S.erase i.val) (erase_ssubset i.property)
    rw [card_erase_of_mem i.property, hk, Nat.succ_sub_one] at hi
    simp only [hi]

/-- The optimal online values agree for independent nonnegative offers. -/
theorem secretary_eq : M.secretary I.law = ProphetSeparation.General.online I := by
  rw [M.bellman_value n _ (offers I), bellman_eq I M, card_univ, Fintype.card_fin]
  rfl

/-- The unrestricted upstream infimum bounds the adaptive constant from below. -/
theorem sharp_le_adaptive : M.c ≤ c_adaptive := by
  apply le_csInf ProphetSeparation.ratios_nonempty
  rintro _ ⟨m, hm, J, hp, rfl⟩
  have hv : Valid J.law := ⟨hm, offers J, by rwa [prophet_eq J hm]⟩
  rw [← secretary_eq J M, ← prophet_eq J hm]
  exact (M.c_le_psAt m hm).trans (M.psAt_le J.law hv)

end RunningComparison
