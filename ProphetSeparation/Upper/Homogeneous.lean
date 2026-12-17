module

public import ProphetSeparation.Bellman
public import ProphetSeparation.Winner
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One sure offer with identical independent competitors

`online_eq` reduces the full Bellman recursion to two scalar recursions in the
number of competitors. `noHit_eq` computes the probability that no competitor
reaches a given threshold, independently of the sure offer.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Upper

open Finset Real

/-- A sure offer. -/
def sure (a : ℝ) (ha : 0 ≤ a) : Law :=
  ⟨{a}, fun _ ↦ 1, by simpa, by simp, by simp⟩

/-- Label zero is special. All other labels have the same law. -/
def game (a : ℝ) (ha : 0 ≤ a) (L : Law) (N : ℕ) : Instance (N + 1) :=
  fun i ↦ if i = 0 then sure a ha else L

variable (a : ℝ) (ha : 0 ≤ a) (L : Law) {N : ℕ}

/-- Bellman step in homogeneous coordinates. -/
def step (L : Law) (w y : ℝ) : ℝ := L.mean fun v ↦ max (w * v) y

/-- Value with only competitors, indexed by remaining count. -/
def solo (L : Law) : ℕ → ℝ
  | 0 => 0
  | j + 1 => step L 1 (solo L j)

/-- Value with the sure offer and `j` remaining competitors. -/
def live (a : ℝ) (L : Law) : ℕ → ℝ
  | 0 => a
  | j + 1 => (max a (solo L (j + 1)) + (j + 1 : ℕ) * step L 1 (live a L j)) /
      ((j + 1 : ℕ) + 1 : ℝ)

theorem step_smul (w y : ℝ) (hw : 0 ≤ w) :
    w * step L 1 y = step L w (w * y) := by
  simp only [step, Law.mean, mul_sum, one_mul]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [mul_left_comm, mul_max_of_nonneg _ _ hw]

theorem step_nonneg (w y : ℝ) (hw : 0 ≤ w) : 0 ≤ step L w y :=
  sum_nonneg fun v hv ↦ mul_nonneg (L.mass_nonneg v hv)
    ((mul_nonneg hw (L.value_nonneg v hv)).trans (le_max_left _ _))

theorem solo_nonneg (j : ℕ) : 0 ≤ solo L j := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact step_nonneg L 1 _ zero_le_one

private theorem bellman_solo (j : ℕ) (S : Finset (Fin (N + 1)))
    (hc : S.card = j) (hz : 0 ∉ S) :
    bellman (game a ha L N) j S = solo L j := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih =>
    rw [bellman, solo, nextMean]
    have e (i) (hi : i ∈ S) :
        (game a ha L N i).mean (fun v ↦ max v (bellman (game a ha L N) j (S.erase i))) =
          step L 1 (solo L j) := by
      rw [ih _ (by rw [card_erase_of_mem hi, hc, Nat.succ_sub_one])
        (fun h ↦ hz (mem_of_mem_erase h))]
      have hne : i ≠ 0 := fun h ↦ hz (h ▸ hi)
      simp [game, hne, step]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, hc, mul_div_cancel_left₀]
    positivity

private theorem bellman_live (j : ℕ) (S : Finset (Fin (N + 1)))
    (hc : S.card = j + 1) (hz : 0 ∈ S) :
    bellman (game a ha L N) (j + 1) S = live a L j := by
  induction j generalizing S with
  | zero =>
    have h : S.erase 0 = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hz, hc])
    rw [bellman, nextMean, ← add_sum_erase _ _ hz, h, hc]
    simp [game, Law.mean, sure, bellman, live, ha]
  | succ j ih =>
    rw [bellman, nextMean, ← add_sum_erase _ _ hz, live]
    have e (i) (hi : i ∈ S.erase 0) :
        (game a ha L N i).mean
          (fun v ↦ max v (bellman (game a ha L N) (j + 1) (S.erase i))) =
          step L 1 (live a L j) := by
      obtain ⟨hne, hi'⟩ := mem_erase.mp hi
      rw [ih _ (by rw [card_erase_of_mem hi', hc, Nat.succ_sub_one])
        (mem_erase.mpr ⟨Ne.symm hne, hz⟩)]
      simp [game, hne, step]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, card_erase_of_mem hz, hc,
      Nat.succ_sub_one, bellman_solo _ _ _ _ _
        (by rw [card_erase_of_mem hz, hc, Nat.succ_sub_one]) (notMem_erase _ _)]
    simp [game, Law.mean, sure]

/-- Reduction for the finite game with identity-dependent, history-dependent policies. -/
theorem online_eq (N : ℕ) : online (game a ha L N) = live a L N :=
  bellman_live a ha L N univ (by simp) (mem_univ _)

/-- Pending value multiplied by the time step and the number of possible sure slots. -/
def scaled (h : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) * h * live a L j

theorem scaled_zero (h : ℝ) : scaled a L h 0 = h * a := by
  simp [scaled, live]

theorem scaled_succ (h : ℝ) (hh : 0 ≤ h) (j : ℕ) :
    scaled a L h (j + 1) = step L (((j : ℝ) + 1) * h) (scaled a L h j) +
      h * max a (solo L (j + 1)) := by
  unfold scaled
  rw [live, ← step_smul _ _ _ (by positivity)]
  push_cast
  field_simp
  ring

include ha in
theorem live_nonneg (j : ℕ) : 0 ≤ live a L j := by
  cases j with
  | zero => exact ha
  | succ j =>
    rw [live]
    exact div_nonneg (add_nonneg (ha.trans (le_max_left _ _))
      (mul_nonneg (Nat.cast_nonneg _) (step_nonneg L 1 _ zero_le_one))) (by positivity)

theorem online_le_scaled (h : ℝ) (hh : (N : ℝ) * h = 1) (hp : 0 ≤ h) :
    online (game a ha L N) ≤ scaled a L h N := by
  rw [online_eq, scaled, add_mul, hh, one_mul]
  exact le_mul_of_one_le_left (live_nonneg a ha L N) (le_add_of_nonneg_right hp)

/-- Single-draw probability of missing a threshold. -/
def miss (L : Law) (z : ℝ) : ℝ := L.mean fun v ↦ if v < z then 1 else 0

theorem miss_nonneg (z : ℝ) : 0 ≤ miss L z :=
  sum_nonneg fun v hv ↦ mul_nonneg (L.mass_nonneg v hv) (by dsimp; split <;> simp)

/-- No competitor reaches the threshold. -/
def noHit (z : ℝ) (x : Fin (N + 1) → ℝ) : ℝ :=
  ∏ i ∈ (univ : Finset (Fin (N + 1))).erase 0, if x i < z then 1 else 0

theorem noHit_eq (N : ℕ) (z : ℝ) :
    joint (game a ha L N) (noHit z) = miss L z ^ N := by
  unfold noHit
  rw [joint_prod_on (game a ha L N) _ (fun _ v ↦ if v < z then 1 else 0)]
  have e (i : Fin (N + 1)) (hi : i ∈ univ.erase 0) :
      (game a ha L N i).mean (fun v ↦ if v < z then 1 else 0) = miss L z := by
    simp [game, (mem_erase.mp hi).1, miss]
  rw [prod_congr rfl e, prod_const, card_erase_of_mem (mem_univ _)]
  simp

theorem noHit_le (N : ℕ) (z r : ℝ) (h : (N : ℝ) * (1 - miss L z) ≥ r) :
    joint (game a ha L N) (noHit z) ≤ exp (-r) := by
  rw [noHit_eq]
  calc
    _ ≤ exp (miss L z - 1) ^ N := pow_le_pow_left₀ (miss_nonneg L z)
      (by linarith [add_one_le_exp (miss L z - 1)]) _
    _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; linarith

/-- Prophet expectation with an auxiliary deterministic floor. -/
def floorValue (N : ℕ) (z : ℝ) : ℝ :=
  joint (game a ha L N) fun x ↦ max z (best x)

theorem floorValue_price (N : ℕ) : floorValue a ha L N a = prophet (game a ha L N) := by
  refine le_antisymm (joint_mono _ ?_) (joint_mono _ fun _ _ ↦ le_max_right _ _)
  intro x hx
  have h : x 0 = a := by simpa [game, sure] using hx 0
  apply max_le _ le_rfl
  have hn : (univ : Finset (Fin (N + 1))).Nonempty := ⟨0, mem_univ _⟩
  rw [best, dite_eq_left hn, ← h]
  exact le_sup' x (mem_univ _)

theorem floorValue_le (N : ℕ) {u v : ℝ} (hu : u ≤ v) :
    floorValue a ha L N v ≤ floorValue a ha L N u +
      (v - u) * joint (game a ha L N) (noHit v) := by
  let I := game a ha L N
  have h : floorValue a ha L N v ≤
      joint I (fun x ↦ max u (best x) + (v - u) * noHit v x) := by
    apply joint_mono
    intro x _
    have hn : 0 ≤ noHit v x := prod_nonneg fun i _ ↦ by split <;> simp
    by_cases h : v ≤ best x
    · rw [max_eq_right h, max_eq_right (hu.trans h)]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) hn)
    · have hb : best x < v := lt_of_not_ge h
      have he : noHit v x = 1 := by
        refine prod_eq_one fun i _ ↦ ite_eq_left (lt_of_le_of_lt ?_ hb)
        rw [best, dite_eq_left ⟨i, mem_univ _⟩]
        exact le_sup' x (mem_univ _)
      rw [he, mul_one, max_eq_left hb.le]
      linarith [le_max_left u (best x)]
  refine h.trans_eq ?_
  simp only [I, floorValue, joint, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem floorValue_top (N : ℕ) (z : ℝ) : z ≤ floorValue a ha L N z := by
  have h : joint (game a ha L N) (fun _ ↦ z) = z := by
    simpa [joint, sum_mul] using congrArg (· * z) (joint_one (game a ha L N))
  exact h.ge.trans (joint_mono _ fun _ _ ↦ le_max_left _ _)

/-- Expected increase above the current floor from levels of equal intensity,
listed in increasing order. -/
def income (p : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | b, v :: vs => (v - b) * (1 - exp (-((vs.length + 1 : ℕ) * p))) + income p v vs

/-- The adjacent intervals of an increasing price list, with a top cap. -/
def Ordered (cap : ℝ) : ℝ → List ℝ → Prop
  | b, [] => b ≤ cap
  | b, v :: vs => b ≤ v ∧ Ordered cap v vs

/-- Scaled lower bounds on the tails at every listed price. -/
def Tails (L : Law) (N : ℕ) (p : ℝ) : List ℝ → Prop
  | [] => True
  | v :: vs => (vs.length + 1 : ℕ) * p ≤ (N : ℝ) * (1 - miss L v) ∧ Tails L N p vs

theorem floorValue_income {p b cap bonus : ℝ} {vs : List ℝ}
    (ho : Ordered cap b vs) (ht : Tails L N p vs)
    (hb : ∀ z ≤ cap, z + bonus ≤ floorValue a ha L N z) :
    b + income p b vs + bonus ≤ floorValue a ha L N b := by
  induction vs generalizing b with
  | nil =>
    rw [income, add_zero]
    exact hb b ho
  | cons v vs ih =>
    obtain ⟨h, ho⟩ := ho
    obtain ⟨hm, ht⟩ := ht
    have he := noHit_le a ha L N v _ hm
    rw [income]
    linarith only [ih ho ht, floorValue_le a ha L N h,
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h)]

/-- A jackpot of size `K` and total hit intensity at least `1/K` supplies
a nearly unit bonus above any floor below the cap. -/
theorem jackpot_bonus {K cap z : ℝ} (hk : 0 < K) (hc : cap ≤ K) (hz : z ≤ cap)
    (hm : 1 / K ≤ (N : ℝ) * (1 - miss L K)) :
    z + (K - cap) / (K + 1) ≤ floorValue a ha L N z := by
  have he : exp (-(1 / K)) ≤ K / (K + 1) := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    have e := mul_le_mul_of_nonneg_right (add_one_le_exp (1 / K)) hk.le
    rw [add_mul, div_mul_cancel₀ _ hk.ne', one_mul] at e
    linarith
  have h := (noHit_le a ha L N K _ hm).trans he
  have hm' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hz.trans hc))
  have hi := floorValue_le a ha L N (hz.trans hc)
  have hi' := floorValue_top a ha L N K
  calc
    _ ≤ z + (K - z) / (K + 1) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))
    _ = K - (K - z) * (K / (K + 1)) := by field_simp; ring
    _ ≤ _ := by linarith

end ProphetSeparation.Upper
