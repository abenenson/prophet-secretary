module

public import ProphetSeparation.Sharp.Physical
public import ProphetSeparation.Date.Padding
import Mathlib.Tactic.NormNum

/-!
# A finite upper bound on the general first-eligible guarantee

The witness uses a sure offer, a second named Bernoulli offer, and an
ordinary population with a rare jackpot. We first bound all independent
date rules on this game. Padding then transfers the bound to the worst-case
positional guarantee.
-/

@[expose] public noncomputable section

namespace ProphetSeparation

namespace Sharp

open Finset Upper

private def partition (n : ℕ) (h : n = N) :
    Labels (Date.plus (game D.a D.base ordinary n) named) where
  sureId := Fin.succ (0 : Fin (n+1))
  markId := 0
  group := (univ.erase (Fin.succ (0 : Fin (n+1)))).erase 0
  apart := by simp
  outside := notMem_erase _ _
  all := by rw [insert_erase (by simp), insert_erase (mem_univ _)]
  one := by rw [Date.plus_succ, game, ite_eq_left rfl]
  second := Date.plus_zero _ _
  count := by
    rw [card_erase_of_mem (by simp), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    omega
  draws := by
    intro i hi
    cases i using Fin.cases with
    | zero => simp at hi
    | succ j =>
      have hj : j ≠ 0 :=
        fun e ↦ (mem_erase.mp (mem_erase.mp hi).2).1 (congrArg Fin.succ e)
      rw [Date.plus_succ, game, ite_eq_right hj]

/-- The uniform payment ceiling on the two-named-label game in units of 1.218. -/
theorem date_payment (a : Date.Rule (N+1+1)) : Date.payment twoNamed a ≤ val Cover.bound := by
  obtain ⟨b, hb, he⟩ := skip_zero twoNamed a
  exact he.trans ((partition N rfl).payment_le hb)

end Sharp

/-- The general first-eligible guarantee is strictly below 0.722260.
We bound all independent date rules on the explicit finite instance
`Sharp.twoNamed` and use padding to transfer the bound to `c_first`. -/
theorem c_first_lt_sharp : c_first < 0.72226 := by
  by_contra! h
  have hc : (0.72225999:ℝ) < c_first := lt_of_lt_of_le (by norm_num) h
  obtain ⟨a, ha⟩ := Date.position_to_date (Nat.succ_pos _) Sharp.twoNamed hc
  have h₁ := ha.trans (Sharp.date_payment a)
  have h₂ := mul_le_mul_of_nonneg_left Sharp.benchmark (show (0:ℝ) ≤ 0.72225999 by norm_num)
  have hv : Sharp.val Sharp.Cover.bound < (0.72225999:ℝ) * 1.992827 := by
    norm_num [Sharp.val, Sharp.Cover.bound, Upper.unit, Sharp.S]
  exact (not_lt_of_ge (h₂.trans h₁)) hv

end ProphetSeparation
