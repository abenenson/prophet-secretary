module

public import ProphetSeparation.OneFlag.Scalar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform upper bound for arbitrary eligibility tables

Combine the value with label zero pending with the value once it is
absent. The latter receives weight equal to the number of elapsed slots.
Both continuations use the same next table row, even when earlier labels
differ. No permutation invariance of the rule is assumed.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.OneFlag

open Finset Barrier

private theorem act_eq {j : Fin 32768} (hj : j ≠ 0) (f : Rule) (hz : f 0 = false)
    (x : ℝ) : act (phiGame j) f x = if f phiB then (1-phiR)*x + phiR*phiB else x := by
  rw [act, ordinary hj]
  by_cases h : f phiB <;> simp [hz, h]
  ring

private theorem act_special (f : Rule) (x : ℝ) (hx : 0 ≤ x) :
    act (phiGame 0) f x ≤ phiP + x := by
  have h := (act_bounds (phiGame 0) f).2
  rw [special] at h
  simp only [id, mul_zero, zero_add, mul_one] at h
  rw [act_affine]
  exact add_le_add h (mul_le_of_le_one_left hx (pass_mem _ _).2)

private theorem combine {i k : ℕ} (hi : i + (k+1) = 32767)
    {j : Fin 32768} (hj : j ≠ 0) (g : Rule) (hz : g 0 = false)
    {x y : ℝ} (hx : x ≤ phiB)
    (h : ((k:ℝ)+1)*y + ((i:ℝ)+1)*x ≤ phiP*phiCap k) :
    phiP + (x + phiR*phiB) + ((k:ℝ)+1)*act (phiGame j) g y + (i:ℝ)*act (phiGame j) g x ≤
      phiP * phiCap (k+1) := by
  rw [act_eq hj g hz, act_eq hj g hz]
  have hc : (i:ℝ) + (k+1) = 32767 := by exact_mod_cast hi
  split
  · have ht := mul_le_mul_of_nonneg_left (cap_step k).2 p_pos.le
    have hs := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr r_le)
    unfold phiD phiP phiR phiB at *
    linarith only [hc, hx, ht, hs]
  · have ht := mul_le_mul_of_nonneg_left (cap_step k).1 p_pos.le
    unfold phiD phiP phiR phiB at *
    linarith only [ht, h]

variable (e : FirstEligible 32768) (hz : ∀ i j, e i j 0 = false)
  {S : Finset (Fin 32768)} {k : ℕ}

include hz in
private theorem absent (hc : S.card = k) (h0 : 0 ∉ S) (i : ℕ) :
    run phiGame e k S i ≤ phiB := by
  induction k generalizing S i with
  | zero => exact b_pos.le
  | succ k ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
    rw [run_mul phiGame e hc]
    have hb : ((k:ℝ)+1)*phiB = ∑ _j ∈ S, phiB := by
      rw [sum_const, nsmul_eq_mul, hc, Nat.cast_succ]
    rw [hb]
    refine sum_le_sum fun j hj ↦ ?_
    have hn : j ≠ 0 := fun h ↦ h0 (h ▸ hj)
    have he : (S.erase j).card = k := by rw [card_erase_of_mem hj, hc, Nat.succ_sub_one]
    have ht := ih he (fun h ↦ h0 (mem_of_mem_erase h)) (i+1)
    rw [act_eq hn _ (hz i j)]
    split
    · linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr r_le)]
    · exact ht

private theorem pending (hc : S.card = k) (h0 : 0 ∉ S) (i : ℕ) :
    ((k:ℝ)+1) * run phiGame e (k+1) (insert 0 S) i =
      act (phiGame 0) (e i 0) (run phiGame e k S (i+1)) +
      ∑ j ∈ S, act (phiGame j) (e i j) (run phiGame e k (insert 0 (S.erase j)) (i+1)) := by
  rw [run_mul phiGame e (by rw [card_insert_of_notMem h0, hc]), sum_insert h0, erase_insert h0]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj ↦ ?_)
  have hn : j ≠ 0 := fun h ↦ h0 (h ▸ hj)
  rw [erase_insert_of_ne hn.symm]

include hz in
private theorem pair_le (hc : S.card = k) (h0 : 0 ∉ S) {i : ℕ} (hi : i+k = 32767) :
    ((k:ℝ)+1) * run phiGame e (k+1) (insert 0 S) i + i * run phiGame e k S i ≤
      phiP * phiCap k := by
  induction k generalizing S i with
  | zero =>
    rw [pending e hc h0, card_eq_zero.mp hc, sum_empty, run, run, cap_zero]
    simpa using act_special (e i 0) 0 le_rfl
  | succ k ih =>
    have hm (j) (hj : j ∈ S) : (phiGame j).mean id ≤ phiR*phiB := by
      have hn : j ≠ 0 := fun h ↦ h0 (h ▸ hj)
      simp [ordinary hn]
    have hd := deletion phiGame e (mul_nonneg r_pos.le b_pos.le) hc hm (i+1)
    have ha := act_special (e i 0) _ (run_nonneg phiGame e (k+1) S (i+1))
    have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ (k:ℝ)+1 by positivity)
    have he (j) (hj : j ∈ S) :
        phiP + (run phiGame e k (S.erase j) (i+1) + phiR*phiB) +
        ((k:ℝ)+1)*act (phiGame j) (e i j) (run phiGame e (k+1) (insert 0 (S.erase j)) (i+1)) +
        (i:ℝ)*act (phiGame j) (e i j) (run phiGame e k (S.erase j) (i+1)) ≤ phiP*phiCap (k+1) := by
      have hn : j ≠ 0 := fun h ↦ h0 (h ▸ hj)
      have hj' : (S.erase j).card = k := by rw [card_erase_of_mem hj, hc, Nat.succ_sub_one]
      have hh : 0 ∉ S.erase j := fun h ↦ h0 (mem_of_mem_erase h)
      apply combine hi hn _ (hz i j) (absent e hz hj' hh (i+1))
      simpa only [Nat.cast_succ] using ih hj' hh (i := i+1) (by omega)
    have ht := sum_le_sum he
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hc, Nat.cast_succ] at hd
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hc, Nat.cast_succ] at ht
    have hr := congrArg (fun x ↦ (i:ℝ)*x) (run_mul phiGame e hc i)
    rw [pending e hc h0]
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
    linarith only [ha', hd, ht, hr]

/-- The payment ceiling is uniform over all first-eligible tables on this instance. -/
theorem payment (e : FirstEligible 32768) :
    reward phiGame (first e) ≤ phiP * (1214784 / 1000000) := by
  let g : FirstEligible 32768 := fun i j x ↦ if x = 0 then false else e i j x
  have hg : ∀ i j, g i j 0 = false := by simp [g]
  have he := play_le_run phiGame e hg (fun i j x _ hx ↦ by simp [g, hx.ne'])
    32768 univ []
  refine he.trans ?_
  have hc : (univ.erase (0 : Fin 32768)).card = 32767 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have h := pair_le g hg hc (notMem_erase _ _) (i := 0) (by decide)
  rw [insert_erase (mem_univ _), Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat,
    show (32767:ℝ)+1 = 32768 by norm_num] at h
  change run phiGame g 32768 univ 0 ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left cap_bound p_pos.le]

end ProphetSeparation.OneFlag
