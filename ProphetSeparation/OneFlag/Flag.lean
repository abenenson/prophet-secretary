module

public import ProphetSeparation.OneFlag.Scalar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Payment of the explicit one-flag policy

After label zero's rejection, play takes the first ordinary success.
Beforehand the distinguished slot is uniform among all remaining slots.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.OneFlag

open Finset

/-- Payoff after the flag is set. -/
def phiSolo (k : ℕ) : ℝ := phiB*(1-phiMiss k)

/-- Payoff before the flag is set, multiplied by the number of slots. -/
def phiLive (k : ℕ) : ℝ :=
  ((k:ℝ)+1)*phiP + (1-phiP)*phiB*((k:ℝ)+1 - (1-phiMiss (k+1))/phiR)

private theorem solo_step (k : ℕ) : (1-phiR)*phiSolo k + phiR*phiB = phiSolo (k+1) := by
  rw [phiSolo, phiSolo, miss_succ]
  ring

private theorem live_zero : phiLive 0 = phiP := by
  rw [phiLive, miss_succ, miss_zero]
  norm_num [phiR]

private theorem live_step (k : ℕ) :
    (1-phiP)*phiSolo (k+1) + phiP + phiLive k = phiLive (k+1) := by
  unfold phiLive phiSolo
  rw [miss_succ (k+1), Nat.cast_succ]
  unfold phiR
  ring

variable {S : Finset (Fin 32768)} {h : History 32768}

private theorem flag_after {k : ℕ} (hc : S.card = k) (hz : 0 ∉ S)
    (hh : 0 ∈ h.map Prod.fst) : play phiGame flag k S h = phiSolo k := by
  induction k generalizing S h with
  | zero => simp [play, phiSolo, miss_zero]
  | succ k ih =>
    rw [play, nextMean]
    have he (j) (hj : j ∈ S) :
        (phiGame j).mean (fun v ↦ if flag h j v then v else
          play phiGame flag k (S.erase j) ((j,v)::h)) = phiSolo (k+1) := by
      have hn : j ≠ 0 := fun e ↦ hz (e ▸ hj)
      have hc' : (S.erase j).card = k := by rw [card_erase_of_mem hj, hc, Nat.succ_sub_one]
      rw [ordinary hn]
      have h0 := ih (h := (j,0)::h) hc' (fun t ↦ hz (mem_of_mem_erase t)) (by simp [hh])
      simpa [flag, hh, b_pos, h0] using solo_step k
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, hc, mul_div_cancel_left₀]
    positivity

private theorem flag_before {k : ℕ} (hc : S.card = k) (hz : 0 ∉ S)
    (hh : 0 ∉ h.map Prod.fst) :
    ((k:ℝ)+1) * play phiGame flag (k+1) (insert 0 S) h = phiLive k := by
  induction k generalizing S h with
  | zero =>
    rw [card_eq_zero.mp hc, live_zero, play, nextMean, sum_insert (notMem_empty _),
      special]
    simp [flag, play]
  | succ k ih =>
    have e0 :
        (phiGame 0).mean (fun v ↦ if flag h 0 v then v else
          play phiGame flag (k+1) ((insert 0 S).erase 0) ((0,v)::h)) =
          (1-phiP)*phiSolo (k+1) + phiP := by
      rw [special, erase_insert hz]
      have h0 := flag_after (h := (0,0)::h) hc hz (by simp)
      simp [flag, h0]
    have he (j) (hj : j ∈ S) :
        ((k:ℝ)+1) * (phiGame j).mean (fun v ↦ if flag h j v then v else
          play phiGame flag (k+1) ((insert 0 S).erase j) ((j,v)::h)) = phiLive k := by
      have hn : j ≠ 0 := fun e ↦ hz (e ▸ hj)
      have hc' : (S.erase j).card = k := by rw [card_erase_of_mem hj, hc, Nat.succ_sub_one]
      have ih' (v : ℝ) := ih (h := (j,v)::h) hc' (fun t ↦ hz (mem_of_mem_erase t))
        (by simp [hh, hn.symm])
      rw [ordinary hn, erase_insert_of_ne hn.symm]
      simp [flag, hh, hn]
      linear_combination (1-phiR) * ih' 0 + phiR * ih' phiB
    rw [play, nextMean, card_insert_of_notMem hz, hc, Nat.cast_succ (k+1),
      mul_div_cancel₀ _ (by positivity), sum_insert hz, e0, ← live_step]
    congr 1
    apply mul_left_cancel₀ (show (k:ℝ)+1 ≠ 0 by positivity)
    rw [mul_sum, sum_congr rfl he, sum_const, nsmul_eq_mul, hc, Nat.cast_succ]

theorem flag_exact : 32768 * reward phiGame flag = phiLive 32767 := by
  have hc : (univ.erase (0 : Fin 32768)).card = 32767 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have t := flag_before (h := []) hc (notMem_erase _ _) (by simp)
  rw [insert_erase (mem_univ _)] at t
  simpa only [reward, Nat.cast_ofNat, show (32767:ℝ)+1 = 32768 by norm_num] using t

theorem flag_lower : phiP * (1365738 / 1000000) ≤ reward phiGame flag := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 32768 by norm_num)
  rw [flag_exact, phiLive, Nat.cast_ofNat]
  change _ ≤ (32767+1)*phiP + (1-phiP)*phiB*(32767+1 - (1-phiMiss 32768)/phiR)
  unfold phiP phiB phiR
  linarith only [all_miss]

theorem flag_pos : 0 < reward phiGame flag :=
  lt_of_lt_of_le (mul_pos p_pos (by norm_num)) flag_lower

/-- While zero is pending we can still earn at least its mean. Once
it has gone, only ordinary offers remain, so their price bounds the value. -/
private theorem continuation {k : ℕ} (hc : S.card = k) :
    (0 ∈ S → phiP ≤ bellman phiGame k S) ∧ (0 ∉ S → bellman phiGame k S ≤ phiB) := by
  induction k generalizing S with
  | zero =>
    rw [card_eq_zero.mp hc]
    simp [bellman, b_pos.le]
  | succ k ih =>
    have hp : 0 < (S.card : ℝ) := by rw [hc]; positivity
    have he (j) (hj : j ∈ S) : (S.erase j).card = k := by
      rw [card_erase_of_mem hj, hc, Nat.succ_sub_one]
    rw [bellman, nextMean]
    constructor
    · intro h0
      rw [le_div_iff₀ hp, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun j hj ↦ ?_
      by_cases hn : j = 0
      · subst j
        rw [special]
        exact le_add_of_nonneg_of_le
          (mul_nonneg (sub_nonneg.mpr p_le) (le_max_left _ _))
          (le_mul_of_one_le_right p_pos.le (le_max_left _ _))
      · have ht := (ih (he j hj)).1 (mem_erase_of_ne_of_mem (Ne.symm hn) h0)
        rw [ordinary hn]
        have ha := mul_le_mul_of_nonneg_left (ht.trans (le_max_right 0 _))
          (sub_nonneg.mpr r_le)
        have hb := mul_le_mul_of_nonneg_left (ht.trans (le_max_right phiB _)) r_pos.le
        linarith only [ha, hb]
    · intro h0
      rw [div_le_iff₀ hp, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun j hj ↦ ?_
      have hn : j ≠ 0 := fun h ↦ h0 (h ▸ hj)
      have ht := (ih (he j hj)).2 fun h ↦ h0 (mem_of_mem_erase h)
      rw [ordinary hn, max_eq_left ht]
      linarith only [mul_le_mul_of_nonneg_left (max_le b_pos.le ht) (sub_nonneg.mpr r_le)]

private theorem flag_bellman {k : ℕ} (hc : S.card = k)
    (hh : 0 ∈ h.map Prod.fst ↔ 0 ∉ S) :
    play phiGame flag k S h = bellman phiGame k S := by
  induction k generalizing S h with
  | zero => rfl
  | succ k ih =>
    rw [play, bellman, nextMean, nextMean]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have he : (S.erase j).card = k := by rw [card_erase_of_mem hj, hc, Nat.succ_sub_one]
    have hnext (v : ℝ) := ih (h := (j,v)::h) he (by
      by_cases hn : j = 0
      · simp [hn]
      · simp [hh, (Ne.symm hn)])
    have hz := bellman_nonneg phiGame k (S.erase j)
    by_cases hn : j = 0
    · subst j
      have ht := (continuation he).2 (notMem_erase _ _)
      have hb := ht.trans (show phiB ≤ 1 by norm_num [phiB])
      rw [special, special]
      simp [flag, hnext, max_eq_right hz, max_eq_left hb]
    · rw [ordinary hn, ordinary hn]
      by_cases h0 : 0 ∈ S
      · have ht := (continuation he).1 (mem_erase_of_ne_of_mem (Ne.symm hn) h0)
        have hb := (show phiB ≤ phiP by norm_num [phiB, phiP]).trans ht
        simp [flag, hnext, hn, hh, h0, max_eq_right hz, max_eq_right hb]
      · have ht := (continuation he).2 fun h ↦ h0 (mem_of_mem_erase h)
        simp [flag, hnext, hh, h0, b_pos, max_eq_right hz, max_eq_left ht]

/-- On this instance the single arrival flag suffices for the full online optimum. -/
theorem flag_optimal : reward phiGame flag = online phiGame := by
  exact flag_bellman (S := univ) (h := []) (by simp) (by simp)

end ProphetSeparation.OneFlag
