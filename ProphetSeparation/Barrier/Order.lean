module

public import ProphetSeparation.Upper.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A deletion inequality for first-eligible policies

When the sure offer is taken out of the game, removing a uniformly random
competitor and keeping the initial slot fixed costs at most one competitor's
mean. `deletion` proves this by exchanging two sums over distinct labels.
The eligibility tables may distinguish every identity.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Barrier

open Finset Upper

variable {n : ℕ}

/-- A policy table restricted to one identity and one slot. -/
abbrev Rule := ℝ → Bool

/-- Expected return from applying a rule with continuation `x`. -/
def act (L : Law) (f : Rule) (x : ℝ) : ℝ :=
  L.mean fun v ↦ if f v then v else x

/-- Probability that the rule passes to the next offer. -/
def pass (L : Law) (f : Rule) : ℝ :=
  L.mean fun v ↦ if f v then 0 else 1

/-- Recursion with an explicit slot counter. -/
def run (I : Instance n) (e : FirstEligible n) :
    ℕ → Finset (Fin n) → ℕ → ℝ
  | 0, _, _ => 0
  | k + 1, S, i =>
    (∑ j ∈ S, act (I j) (e i j) (run I e k (S.erase j) (i+1))) / S.card

theorem act_affine (L : Law) (f : Rule) (x : ℝ) :
    act L f x = act L f 0 + pass L f * x := by
  unfold act pass Law.mean
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases h : f v <;> simp [h]

theorem pass_mem (L : Law) (f : Rule) : pass L f ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact sum_nonneg fun v hv ↦ mul_nonneg (L.mass_nonneg v hv) (by dsimp; split <;> simp)
  · rw [← L.total]
    exact sum_le_sum fun v hv ↦ mul_le_of_le_one_right (L.mass_nonneg v hv)
      (by dsimp; split <;> simp)

theorem act_bounds (L : Law) (f : Rule) : act L f 0 ∈ Set.Icc (0 : ℝ) (L.mean id) := by
  constructor
  · exact sum_nonneg fun v hv ↦ mul_nonneg (L.mass_nonneg v hv)
      (by dsimp; split; exact L.value_nonneg v hv; exact le_rfl)
  · exact sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
      (by dsimp; split; exact le_rfl; exact L.value_nonneg v hv) (L.mass_nonneg v hv)

variable (I : Instance n) (e : FirstEligible n)

theorem run_nonneg (k : ℕ) (S : Finset (Fin n)) (i : ℕ) : 0 ≤ run I e k S i := by
  induction k generalizing S i with
  | zero => exact le_rfl
  | succ k ih =>
    rw [run]
    refine div_nonneg (sum_nonneg fun j _ ↦ ?_) (Nat.cast_nonneg _)
    rw [act_affine]
    exact add_nonneg (act_bounds _ _).1 (mul_nonneg (pass_mem _ _).1 (ih _ _))

theorem play_le_run {g : FirstEligible n} (hz : ∀ i j, g i j 0 = false)
    (h : ∀ i j, ∀ v ∈ (I j).support, 0 < v → e i j v = g i j v)
    (k : ℕ) (S : Finset (Fin n)) (l : History n) :
    play I (first e) k S l ≤ run I g k S l.length := by
  induction k generalizing S l with
  | zero => exact le_rfl
  | succ k ih =>
    rw [play, run, nextMean]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun j _ ↦ sum_le_sum fun v hv ↦
      mul_le_mul_of_nonneg_left ?_ ((I j).mass_nonneg v hv)
    have hj := ih (S.erase j) ((j, v) :: l)
    rw [List.length_cons] at hj
    simp only [first]
    rcases ((I j).value_nonneg v hv).eq_or_lt with h₀ | hp
    · subst v
      by_cases h₁ : e l.length j 0 <;> simp [h₁, hz, hj, run_nonneg]
    · by_cases h₁ : g l.length j v <;> simp [h _ _ _ hv hp, h₁, hj]

theorem run_mul {k : ℕ} {S : Finset (Fin n)} (hc : S.card = k + 1) (i : ℕ) :
    ((k : ℝ) + 1) * run I e (k + 1) S i =
      ∑ j ∈ S, act (I j) (e i j) (run I e k (S.erase j) (i+1)) := by
  rw [run, hc, Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]

private theorem swap_sum (S : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f i j = ∑ j ∈ S, ∑ i ∈ S.erase j, f i j := by
  have h (g : Fin n → Fin n → ℝ) :
      ∑ i ∈ S, ∑ j ∈ S.erase i, g i j =
        ∑ i ∈ S, (∑ j ∈ S, g i j) - ∑ i ∈ S, g i i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ hi ↦ sum_erase_eq_sub hi
  rw [h f, h (fun i j ↦ f j i), sum_comm]

/-- Removing one uniformly random label changes the expected return by at
most the uniform upper bound on the mean of a single offer. -/
theorem deletion {C : ℝ} (hC : 0 ≤ C) {k : ℕ} {S : Finset (Fin n)}
    (hc : S.card = k+1) (hm : ∀ j ∈ S, (I j).mean id ≤ C) (i : ℕ) :
    ((k : ℝ)+1) * run I e (k+1) S i ≤
      ∑ j ∈ S, (run I e k (S.erase j) i + C) := by
  induction k generalizing S i with
  | zero =>
    rw [run_mul I e hc]
    refine sum_le_sum fun j hj ↦ ?_
    simpa [run] using (act_bounds (I j) (e i j)).2.trans (hm j hj)
  | succ k ih =>
    have he (j) (hj : j ∈ S) : (S.erase j).card = k+1 := by
      rw [card_erase_of_mem hj, hc, Nat.succ_sub_one]
    let f (j l : Fin n) := act (I j) (e i j)
      (run I e k ((S.erase j).erase l) (i+1)) + C
    have h (j) (hj : j ∈ S) :
        ((k : ℝ)+1) * act (I j) (e i j) (run I e (k+1) (S.erase j) (i+1)) ≤
          ∑ l ∈ S.erase j, f j l := by
      have hi := ih (he j hj) (fun l hl ↦ hm l (mem_of_mem_erase hl)) (i+1)
      have hp := pass_mem (I j) (e i j)
      let a := act (I j) (e i j) 0
      have ha : ((k : ℝ)+1) * a = ∑ _ ∈ S.erase j, a := by
        rw [sum_const, nsmul_eq_mul, he j hj, Nat.cast_succ]
      rw [act_affine, mul_add, mul_left_comm, show act (I j) (e i j) 0 = a from rfl, ha]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hp.1)).trans ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun l _ ↦ ?_
      unfold f
      rw [act_affine, mul_add, ← add_assoc]
      exact add_le_add le_rfl (mul_le_of_le_one_left hC hp.2)
    rw [run_mul I e hc]
    apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)+1 by positivity)
    rw [mul_sum, mul_sum]
    refine (sum_le_sum h).trans ?_
    rw [swap_sum]
    refine sum_le_sum fun l hl ↦ ?_
    rw [mul_add, run_mul I e (he l hl)]
    unfold f
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, he l hl, Nat.cast_succ]
    refine add_le_add (sum_le_sum fun j _ ↦ ?_) le_rfl
    rw [erase_right_comm]

theorem run_le {C : ℝ} {k : ℕ} {S : Finset (Fin n)}
    (hc : S.card = k) (hm : ∀ j ∈ S, (I j).mean id ≤ C) (i : ℕ) :
    run I e k S i ≤ k * C := by
  induction k generalizing S i with
  | zero => simp [run]
  | succ k ih =>
    rw [run, div_le_iff₀ (by rw [hc]; positivity : (0 : ℝ) < S.card), mul_comm]
    have hw : (S.card : ℝ) * ((k+1 : ℕ) * C) = ∑ _ ∈ S, (k+1 : ℕ) * C := by
      rw [sum_const, nsmul_eq_mul]
    rw [hw]
    refine sum_le_sum fun j hj ↦ ?_
    have he : (S.erase j).card = k := by rw [card_erase_of_mem hj, hc, Nat.succ_sub_one]
    have hi := ih he (fun l hl ↦ hm l (mem_of_mem_erase hl)) (i+1)
    rw [act_affine, Nat.cast_succ, add_mul, one_mul, add_comm _ C]
    exact add_le_add ((act_bounds _ _).2.trans (hm j hj))
      ((mul_le_of_le_one_left (run_nonneg I e _ _ _) (pass_mem _ _).2).trans hi)

end ProphetSeparation.Barrier
