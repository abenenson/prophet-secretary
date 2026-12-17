module

public import ProphetSeparation.Flags.Prices
import ProphetSeparation.Flags.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting the designated labels
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Flags
open Finset Real
variable {n : ℕ}

theorem fail_le_exp (p : Fin n → ℝ) (hp : ∀ i, p i ≤ 1) (S : Finset (Fin n)) :
    (∏ i ∈ S, (1-p i)) ≤ exp (-(∑ i ∈ S, p i)) := by
  rw [← sum_neg_distrib, exp_sum]
  exact prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hp i))
    fun i _ ↦ by linarith only [add_one_le_exp (-p i)]

private theorem row (I : Instance n) (T : Finset (Fin n)) (y : ℝ) :
    let p := fun i ↦ tail (I i) y
    let s := ∑ i, p i
    let a := pooledHit I (univ \ T) y
    1 - exp (-s) ≤ a ∧ a ≤ hit I y ∧
    hit I y - a ≤ exp (-s) * (1 - ∏ i ∈ T, ((1-p i)*exp (p i))) := by
  intro p s a
  let b := (∏ i ∈ univ \ T, (1-p i)) * exp (-(∑ i ∈ T, p i))
  let h := ∏ i ∈ T, ((1-p i)*exp (p i))
  have hp (i) : p i ≤ 1 := (tail_mem (I i) y).2
  have hb : 0 ≤ b := mul_nonneg (prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp i)) (exp_pos _).le
  have hb' : b ≤ exp (-s) := by
    refine (mul_le_mul_of_nonneg_right (fail_le_exp p hp _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add, ← neg_add, sum_sdiff (subset_univ T)]
  have hh : h ≤ 1 := by
    refine prod_le_one₀ (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hp i)) (exp_pos _).le) ?_
    intro i _
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (-p i)) (exp_pos (p i)).le
    rw [← exp_add,neg_add_cancel,exp_zero] at ht
    linarith only [ht]
  have ha : a = 1-b := by unfold a pooledHit; rw [Finset.sdiff_sdiff_eq_self (subset_univ T)]
  have he : hit I y - a = b*(1-h) := by
    have heq : b*h = ∏ i, (1-p i) := by
      unfold b h
      rw [prod_mul_distrib, ← exp_sum, mul_mul_mul_comm,
        prod_sdiff (subset_univ T), ← exp_add, neg_add_cancel, exp_zero, mul_one]
    rw [ha, mul_sub, heq]
    change (1-∏ i, (1-p i)) - (1-b) = _
    ring
  exact ⟨ha.symm ▸ sub_le_sub_left hb' 1, sub_nonneg.mp (he.symm ▸
    mul_nonneg hb (sub_nonneg.mpr hh)), he.trans_le
      (mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr hh))⟩

theorem proxy_le (I : Instance n) (K : Finset (Fin n)) : proxy I K ≤ prophet I := by
  obtain ⟨a,h⟩ := Prices.exists_cover I
  rw [a.prophet_sum I h, a.proxy_sum I h]
  refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_
    (a.width_nn (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  simpa only [Finset.sdiff_sdiff_eq_self (subset_univ K)] using (row I (univ \ K) (a.x j)).2.1

/-- Both choices of budget applied to the same price rows. The two sets
need not coincide. The second budget is split into m and d. -/
theorem exists_proxy_bounds (I : Instance n) (k m d : ℕ) (hm : 0 < m) :
    (∃ K : Finset (Fin n), K.card ≤ k ∧ 4*(k:ℝ)*(prophet I-proxy I K) ≤ proxy I K) ∧
    (∃ K : Finset (Fin n), K.card ≤ m+d ∧
      8*(d:ℝ)*(prophet I-proxy I K) ≤ (1+1/(m:ℝ))*proxy I K) := by
  obtain ⟨a,h⟩ := Prices.exists_cover I
  let p (j : ℕ) (i : Fin n) := tail (I i) (a.x j)
  let s (j : ℕ) := ∑ i, p j i
  let c (j : ℕ) := a.width j * exp (-s j)
  let P := ∑ j ∈ range (a.N+1), c j * (exp (s j) - 1)
  let L := fun T : Finset (Fin n) ↦
    ∑ j ∈ range (a.N+1), c j * (1 - ∏ i ∈ T, ((1-p j i)*exp (p j i)))
  have hc (j : ℕ) (hj : j ≤ a.N) : 0 ≤ c j := mul_nonneg (a.width_nn hj) (exp_pos _).le
  have hP : 0 ≤ P := sum_nonneg fun j hj ↦ mul_nonneg
    (hc j (Nat.lt_succ_iff.mp (mem_range.mp hj))) (sub_nonneg.mpr (one_le_exp_iff.mpr
      (sum_nonneg fun i _ ↦ (tail_mem (I i) _).1)))
  have low (T : Finset (Fin n)) : P ≤ proxy I (univ \ T) := by
    rw [a.proxy_sum I h]
    refine sum_le_sum fun j hj ↦ ?_
    unfold c
    rw [mul_assoc, mul_sub, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (row I T _).1 (a.width_nn (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  have high (T : Finset (Fin n)) : prophet I - proxy I (univ \ T) ≤ L T := by
    rw [a.prophet_sum I h, a.proxy_sum I h, ← sum_sub_distrib]
    refine sum_le_sum fun j hj ↦ ?_
    unfold c
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (row I T _).2.2 (a.width_nn (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  obtain ⟨⟨T,hT,ht,hh⟩,⟨U,hU,hu,he⟩⟩ := Tail.pooled univ p a.N
    (fun i _ ↦ a.no_tail _ (h i) le_rfl)
    (fun j hj i _ ↦ tail_anti _ (a.step j hj)) (fun _ _ i _ ↦ tail_mem (I i) _) c hc k m d hm
  have hW : 1-exp (-s a.N) ≤ 1 := sub_le_self _ (exp_pos _).le
  constructor
  · refine ⟨univ \ T, by rw [card_sdiff_of_subset hT]; omega, ?_⟩
    exact (mul_le_mul_of_nonneg_left (high T) (by positivity)).trans
      (hh.trans ((mul_le_of_le_one_left hP hW).trans (low T)))
  · refine ⟨univ \ U, by rw [card_sdiff_of_subset hU]; omega, ?_⟩
    exact (mul_le_mul_of_nonneg_left (high U) (by positivity)).trans
      (he.trans (mul_le_mul (add_le_add_left hW _) (low U) hP (by positivity)))

end ProphetSeparation.Flags
