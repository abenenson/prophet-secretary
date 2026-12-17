module

public import ProphetSeparation.Barrier.Payment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From first eligibility to a one-variable family of bounds

Weight the continuation without the sure offer by the number of earlier
slots that would have rejected it. Subtracting the sure value times live
weight leaves a surplus increasing in that weight. The largest possible
weight for a fixed rejection count is obtained by accepting on a suffix.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Barrier

open Finset Upper

/-- The largest remaining weight at time `t` for a suffix of length at least `l`. -/
def weight (l t : ℝ) : ℝ := min 1 (1 - l + t)

/-- A finite-step bound valid for all suffix lengths in `[l,u]`. -/
structure Bound (a l u : ℝ) (G : ℝ → ℝ → ℝ) where
  Y : ℝ → ℝ
  left : 0 ≤ l
  right : l ≤ 1
  initial : a * (u-l) ≤ Y 0
  nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Y t
  jump : ∀ t h, 0 ≤ t → 0 ≤ h → t+h ≤ 1 →
    Y t - a * weight l t + h * G (weight l t) (Y t) ≤
    Y (t+h) - a * weight l (t+h) + h * (Y (t+h) - Y t)

namespace Bound

variable {a l u : ℝ} {G : ℝ → ℝ → ℝ} (P : Bound a l u G)

/-- Allowance for endpoint effects and stepwise discretization. -/
def cost (t : ℝ) : ℝ := a + P.Y t + 4*t

end Bound

variable {N : ℕ} (e : FirstEligible (N+1)) (a : ℝ)

/-- Acceptance of the sure price in slot `i`, encoded as zero or one. -/
def take (i : ℕ) : ℝ := if e i 0 a then 1 else 0

/-- Sure-offer rejections in the first `i` slots, whether reached or not. -/
def rejects (i : ℕ) : ℝ := ∑ j ∈ range i, (1 - take e a j)

theorem take_mem (i : ℕ) : take e a i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold take
  split <;> simp

theorem rejects_step (i : ℕ) :
    rejects e a (i+1) = rejects e a i + 1 - take e a i := by
  rw [rejects, sum_range_succ, rejects, add_sub_assoc]

theorem rejects_mono : Monotone (rejects e a) :=
  fun _ _ hij ↦ sum_le_sum_of_subset_of_nonneg (range_mono hij) fun j _ _ ↦
    sub_nonneg.mpr (take_mem e a j).2

theorem rejects_mem (i : ℕ) : rejects e a i ∈ Set.Icc (0 : ℝ) i := by
  constructor
  · exact sum_nonneg fun j _ ↦ sub_nonneg.mpr (take_mem e a j).2
  · have h := sum_le_sum (s := range i) fun j _ ↦ sub_le_self (1 : ℝ) (take_mem e a j).1
    simpa [rejects] using h

variable (I : Instance (N+1))

/-- Pending value counted once per possible position, with the absent state
weighted by the sure rejections already passed. -/
def pair (k : ℕ) (S : Finset (Fin (N+1))) (i : ℕ) : ℝ :=
  ((k : ℝ)+1) * run I e (k+1) (insert 0 S) i + rejects e a i * run I e k S i

private theorem pending_eq (ha : 0 ≤ a) (hs : I 0 = sure a ha)
    {k : ℕ} {S : Finset (Fin (N+1))} (hc : S.card = k) (hz : 0 ∉ S) (i : ℕ) :
    ((k : ℝ)+1) * run I e (k+1) (insert 0 S) i =
      take e a i * a + (1-take e a i) * run I e k S (i+1) +
      ∑ j ∈ S, act (I j) (e i j) (run I e k (insert 0 (S.erase j)) (i+1)) := by
  rw [run_mul I e (by rw [card_insert_of_notMem hz, hc]), sum_insert hz, erase_insert hz, hs]
  congr 1
  · by_cases h : e i 0 a <;> simp [act, sure, Law.mean, take, h]
  · refine sum_congr rfl fun j hj ↦ ?_
    have h : j ≠ 0 := fun h ↦ hz (h ▸ hj)
    rw [erase_insert_of_ne h.symm]

private theorem pair_le (ha : 0 ≤ a) (hs : I 0 = sure a ha)
    {k : ℕ} {S : Finset (Fin (N+1))} (hc : S.card = k+1) (hz : 0 ∉ S)
    {h c : ℝ} (hh : 0 ≤ h) (hm : ∀ j ∈ S, (I j).mean id ≤ 2*h) (i : ℕ)
    (he : ∀ j ∈ S,
      h * (take e a i * a + (1-take e a i) * (run I e k (S.erase j) (i+1) + 2*h) +
        ((k : ℝ)+1) * act (I j) (e i j) (run I e (k+1) (insert 0 (S.erase j)) (i+1)) +
        rejects e a i * act (I j) (e i j) (run I e k (S.erase j) (i+1))) ≤ c) :
    h * pair e a I (k+1) S i ≤ c := by
  have hd := deletion I e (by positivity) hc hm (i+1)
  have hd' := mul_le_mul_of_nonneg_left hd
    (mul_nonneg hh (sub_nonneg.mpr (take_mem e a i).2))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, hc, Nat.cast_succ] at hd'
  have ht := sum_le_sum he
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, hc, Nat.cast_succ] at ht
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k+1 by positivity)
  unfold pair
  rw [pending_eq e a I ha hs hc hz]
  have hr := congrArg (fun x ↦ h * rejects e a i * x) (run_mul I e hc i)
  linarith only [hd', hr, ht]

variable {a I e} {l u h : ℝ} {G : ℝ → ℝ → ℝ} (P : Bound a l u G)

private theorem weight_le (hh : 0 ≤ h) (hn : h * N = 1) (hl : l ≤ 1 - h * rejects e a N)
    {i k : ℕ} (hi : i + (k+1) = N) :
    h * ((k : ℝ)+1 + rejects e a i - take e a i) ≤ weight l (k*h) := by
  have h₁ : rejects e a (i+1) ≤ i+1 := by simpa using (rejects_mem e a (i+1)).2
  have h₂ := rejects_mono e a (show i+1 ≤ N by omega)
  have hi' : (i : ℝ) + (k+1) = N := by exact_mod_cast hi
  rw [show (k : ℝ)+1 + rejects e a i - take e a i = k + rejects e a (i+1) by
    rw [rejects_step]; ring]
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (show (k : ℝ) + rejects e a (i+1) ≤ N by
      linarith) hh).trans hn.le
  · linarith [mul_le_mul_of_nonneg_left h₂ hh]

private theorem induction_bound (ha : 0 ≤ a) (hs : I 0 = sure a ha)
    (hh : 0 ≤ h) (hn : h * N = 1) (hf : ∀ i j, e i j 0 = false)
    (hb : 1 - h * rejects e a N ∈ Set.Icc l u)
    {k i : ℕ} {S : Finset (Fin (N+1))} (hc : S.card = k) (hz : 0 ∉ S)
    (hi : i + k = N) (hm : ∀ j ∈ S, Light (I j) a h G) :
    h * pair e a I k S i ≤ h * ((k : ℝ) + rejects e a i) * a +
      (P.Y (k*h) - a * weight l (k*h)) + h * P.cost (k*h) := by
  induction k generalizing i S with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    have he : weight l 0 = 1 - l := by
      rw [weight, add_zero, min_eq_right (by linarith [P.left])]
    have hp := P.nonneg 0 (Set.left_mem_Icc.mpr zero_le_one)
    have hx := mul_le_mul_of_nonneg_left hb.2 ha
    have hx' := mul_le_mul_of_nonneg_left (take_mem e a N).2 (mul_nonneg hh ha)
    unfold pair Bound.cost
    rw [pending_eq e a I ha hs hc hz, card_eq_zero.mp hc, sum_empty, run, run,
      Nat.cast_zero, zero_mul, he]
    linarith only [hx, hx', P.initial, mul_nonneg hh hp]
  | succ k ih =>
    have ht : (k : ℝ) * h + h ≤ 1 := by
      have hw : (k : ℝ) + 1 ≤ N := by exact_mod_cast (show k+1 ≤ N by omega)
      linarith [mul_le_mul_of_nonneg_left hw hh]
    have ht₀ : 0 ≤ (k : ℝ) * h := by positivity
    have ht' : (k : ℝ) * h ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀, by linarith⟩
    have hp := P.nonneg _ ht'
    have hE : 0 ≤ h * P.cost (k*h) :=
      mul_nonneg hh (add_nonneg (add_nonneg ha hp) (by positivity))
    have hw := weight_le hh hn hb.1 hi
    have hW : 0 ≤ weight l (k*h) :=
      le_min zero_le_one (add_nonneg (sub_nonneg.mpr P.right) ht₀)
    apply pair_le _ _ _ ha hs hc hz hh (fun j hj ↦ (hm j hj).small) i
    intro j hj
    have hc' : (S.erase j).card = k := by rw [card_erase_of_mem hj, hc, Nat.succ_sub_one]
    have hm' := fun t (ht : t ∈ S.erase j) ↦ hm t (mem_of_mem_erase ht)
    have hB : run I e k (S.erase j) (i+1) ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨run_nonneg _ _ _ _ _, (run_le I e hc' (fun t ht ↦ (hm' t ht).small) _).trans
        (by linarith)⟩
    have hi' := ih hc' (fun hj ↦ hz (mem_of_mem_erase hj)) (show i+1+k = N by omega) hm'
    rw [pair, rejects_step] at hi'
    have hj' := (hm j hj).combine (hf i j) (j := k+1) (m := rejects e a i)
      hh (take_mem e a i) hB hW hp hE (V := run I e (k+1) (insert 0 (S.erase j)) (i+1))
      hw (by convert hi' using 1; ring)
    refine hj'.trans ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    unfold Bound.cost
    linarith only [P.jump _ _ ht₀ hh ht]

/-- Bound from a cell containing the table's sure-acceptance fraction.
The table in this lemma rejects zero. -/
theorem run_bound (ha : 0 ≤ a) (hs : I 0 = sure a ha)
    (hh : 0 ≤ h) (hn : h * N = 1) (hf : ∀ i j, e i j 0 = false)
    (hb : 1 - h * rejects e a N ∈ Set.Icc l u)
    (hm : ∀ j ≠ 0, Light (I j) a h G) :
    run I e (N+1) univ 0 ≤ P.Y 1 + h * P.cost 1 := by
  have hc : ((univ : Finset (Fin (N+1))).erase 0).card = N := by simp
  have hv := induction_bound P ha hs hh hn hf hb hc (notMem_erase _ _) (Nat.zero_add N)
    (fun j hj ↦ hm j (mem_erase.mp hj).1)
  have hw : weight l 1 = 1 := min_eq_left (by linarith [P.right])
  have hr : rejects e a 0 = 0 := by simp [rejects]
  have ht : (N : ℝ) * h = 1 := by rw [mul_comm, hn]
  rw [pair, hr, zero_mul, add_zero, add_zero, insert_erase (mem_univ _), hn, ht, hw] at hv
  have he := mul_nonneg hh (run_nonneg I e (N+1) univ 0)
  linarith only [hv, he, congrArg (· * run I e (N+1) univ 0) hn]

/-- The finite upper bound is uniform over all eligibility tables, including
tables that initially accept a zero payoff. -/
theorem uniform {D : Profile} {K c : ℝ} (hN : 0 < N) (hK : 2 ≤ K)
    (cover : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∃ l u, ∃ Q : Bound D.a l u (gain D.p D.vs),
      b ∈ Set.Icc l u ∧ Q.Y 1 + (1 / N) * Q.cost 1 ≤ c)
    (g : FirstEligible (N+1)) :
    reward (D.witness hN hK) (first g) ≤ c := by
  let e : FirstEligible (N+1) := fun i j v ↦ if v = 0 then false else g i j v
  have he (i j) : e i j 0 = false := by simp [e]
  have h : reward (D.witness hN hK) (first g) ≤ run (D.witness hN hK) e (N+1) univ 0 :=
    play_le_run _ _ he (fun _ _ _ _ hp ↦ by simp [e, hp.ne']) _ _ []
  have hn : 1 / (N : ℝ) * N = 1 := div_mul_cancel₀ 1 (by positivity)
  have hh : 0 ≤ 1 / (N : ℝ) := by positivity
  obtain ⟨hr, hu⟩ := rejects_mem e D.a N
  have hb : 1 - 1 / (N : ℝ) * rejects e D.a N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hu hh).trans hn.le),
      sub_le_self _ (mul_nonneg hh hr)⟩
  obtain ⟨l, u, Q, hq, hc⟩ := cover _ hb
  refine h.trans ((run_bound Q D.base ?_ hh hn he hq ?_).trans hc)
  · simp [Profile.witness, game]
  · intro j hj
    simpa only [Profile.witness, game, ite_eq_right hj] using light D hN hK

end ProphetSeparation.Barrier
