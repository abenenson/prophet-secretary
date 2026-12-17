module

public import ProphetSeparation.Online.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Six
open WidthBarrier Finset

/-! The first two rejected failures have twenty possible ordered identities.
If the two states do not both decline the probe next, at most one state
declines. All prefixes in that state have the same answer after any
fixed third failed coin. We charge each such suffix to its own prefix,
using the earlier loss when the probe would already have been taken. -/

private def pairs (f : Pool → ℕ) :=
  ∑ i ∈ (univ : Pool).erase 5, ∑ j ∈ (univ.erase i).erase (5:Label),
    f ((univ.erase i).erase j)

private theorem prefix_bound (p : Plan 2) (y : Fin 2) (f : Pool → ℕ)
    (h : ∀ S : Pool, 5 ∈ S → S.card = 4 → ∀ z, f S ≤ loss p 4 S z) :
    pairs f ≤ loss p 6 univ y := by
  rw [loss]
  refine le_add_left (sum_le_sum fun i hi ↦ ?_)
  rw [loss]
  refine le_add_left (sum_le_sum fun j hj ↦ h _ ?_ ?_ _)
  · simp [Ne.symm (mem_erase.mp hj).1,Ne.symm (mem_erase.mp hi).1]
  · rw [card_erase_of_mem (mem_erase.mp hj).2,card_erase_of_mem (mem_erase.mp hi).2]
    decide

private def mask (a b c : Bool) (i : Label) :=
  if i = 0 then a else if i = 1 then b else c

private def need (m : ℕ) (b : Bool) :=
  if m = 3 then (if b then 8 else 0) else if m = 2 then (if b then 0 else 4) else 0

private def due (g : Label → Bool) (S : Pool) :=
  ∑ i ∈ S.erase 5, if i.val < 3 then need (coins S) (g i) else 0

/- Only the three answers on the common suffixes enter this finite sum. -/
set_option maxHeartbeats 800000 in
private theorem suffix_sum : ∀ a b c, 48 ≤ pairs (due (mask a b c)) := by
  decide +kernel

private theorem rank_three : pairs (fun S ↦ 6 * cost (coins S) false) = 72 := by
  decide +kernel

private theorem paid_now (S : Pool) (hs : 5 ∈ S) (hc : S.card = 4) (g : Label → Bool) :
    due g S ≤ 6 * cost (coins S) true := by
  have h := coins_le S
  calc
    _ ≤ ∑ _i ∈ S.erase 5, 2 * cost (coins S) true := by
      refine sum_le_sum fun i _ ↦ ?_
      split
      · cases g i <;> interval_cases coins S <;> decide
      · exact Nat.zero_le _
    _ = _ := by rw [sum_const,card_erase_of_mem hs,hc,smul_eq_mul]; omega

private theorem paid_later (p : Plan 2) (S : Pool) (hs : 5 ∈ S)
    (g : Label → Bool) (z : Fin 2)
    (hg : ∀ i : Label, i.val < 3 → p.take 3 (p.update 2 z i) = g i) :
    due g S ≤ ∑ i ∈ S.erase 5, loss p 3 (S.erase i) (p.update 2 z i) := by
  refine sum_le_sum fun i hi ↦ ?_
  split
  next hc =>
    rw [loss,ite_eq_left (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hi).1,hs⟩)]
    refine le_add_right ?_
    change _ ≤ 2 * cost _ (p.take 3 _)
    rw [hg i hc]
    have h := erase_coin (mem_erase.mp hi).2 hc
    have hl := coins_le S
    unfold need cost
    cases g i <;> simp <;> split_ifs <;> omega
  next => exact Nat.zero_le _

/-- Every deterministic two-state plan loses at least 48 units. The
collision uses only the two states at rank three and a common suffix. -/
theorem collision (p : Plan 2) (y : Fin 2) : 48 ≤ loss p 6 univ y := by
  by_cases h : ∀ z, p.take 2 z = false
  · refine le_trans (b := pairs (fun S ↦ 6 * cost (coins S) false))
      (by rw [rank_three]; decide) (prefix_bound p y _ ?_)
    intro S hs _ z
    rw [loss,ite_eq_left hs]
    exact le_add_right (le_of_eq (congrArg (fun b ↦ 6 * cost (coins S) b) (h z).symm))
  obtain ⟨z₀,hz⟩ : ∃ z₀ : Fin 2, ∀ z, p.take 2 z = false → z = z₀ := by
    by_cases h₀ : p.take 2 0 = false
    · refine ⟨0,fun z hz ↦ ?_⟩
      fin_cases z
      · rfl
      · exact (h (by intro j; fin_cases j; exact h₀; exact hz)).elim
    · refine ⟨1,fun z hz ↦ ?_⟩
      fin_cases z
      · exact (h₀ hz).elim
      · rfl
  let g := fun i ↦ p.take 3 (p.update 2 z₀ i)
  refine le_trans (suffix_sum (g 0) (g 1) (g 2)) (prefix_bound p y _ ?_)
  intro S hs hc z
  rw [loss,ite_eq_left hs]
  change _ ≤ 6 * cost (coins S) (p.take 2 z) + ∑ i ∈ S.erase 5, loss p 3 _ _
  cases he : p.take 2 z with
  | true => exact le_add_right (paid_now S hs hc _)
  | false =>
    refine le_add_left (paid_later p S hs _ z ?_)
    intro i hi
    rw [hz z he]
    fin_cases i <;> first | rfl | contradiction

end ProphetSeparation.Online.Six
