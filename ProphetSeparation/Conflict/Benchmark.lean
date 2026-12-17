module

public import ProphetSeparation.Conflict.Actions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper certificate for the expected maximum on the barrier instance

With no offers between adjacent prices, moving a floor from one to the
next increases the expected floored maximum by their difference times
the probability all competitors miss the higher price. `benchmark_upper`
uses downward rounded powers for these probabilities, including the
jackpot, on the same population as the adaptive lower certificate.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Conflict

open Upper Barrier.Example Finset

variable {a u v : ℝ} {L : Law} {N : ℕ}

private theorem all_le (ha : 0 ≤ a) (hau : a ≤ u) (x : Fin (N + 1) → ℝ)
    (hx : ∀ i, x i ∈ (game a ha L N i).support)
    (hl : ∀ i ∈ (univ : Finset (Fin (N + 1))).erase 0, x i ≤ u) : best x ≤ u := by
  rw [best, dite_eq_left ⟨0, mem_univ _⟩]
  refine sup'_le _ _ fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst i
    have h : x 0 = a := by simpa [game, sure] using hx 0
    exact h.le.trans hau
  · exact hl i (mem_erase.mpr ⟨hi, mem_univ _⟩)

private theorem top (ha : 0 ≤ a) (hau : a ≤ u) (hs : ∀ z ∈ L.support, z ≤ u) :
    floorValue a ha L N u ≤ u := by
  let I := game a ha L N
  have hc : joint I (fun _ ↦ u) = u := by
    simpa [joint, sum_mul] using congrArg (· * u) (joint_one I)
  refine le_trans (joint_mono _ ?_) hc.le
  intro x hx
  refine max_le le_rfl (all_le ha hau x hx ?_)
  intro i hi
  exact hs _ (by simpa [I, game, (mem_erase.mp hi).1] using hx i)

/-- Charge the increase in the floor on the event of no hits at `v`. -/
theorem lift_floor (ha : 0 ≤ a) (hau : a ≤ u) (huv : u ≤ v)
    (gap : ∀ z ∈ L.support, z < v → z ≤ u) :
    floorValue a ha L N u + (v - u) * miss L v ^ N ≤ floorValue a ha L N v := by
  let I := game a ha L N
  have h : joint I (fun x ↦ max u (best x) + (v - u) * noHit v x) ≤
      floorValue a ha L N v := by
    apply joint_mono
    intro x hx
    by_cases ht : ∀ i ∈ (univ : Finset (Fin (N + 1))).erase 0, x i < v
    · have hb : best x ≤ u := by
        refine all_le ha hau x hx fun i hi ↦ gap _ ?_ (ht i hi)
        simpa [I, game, (mem_erase.mp hi).1] using hx i
      have he : noHit v x = 1 := prod_eq_one fun i hi ↦ ite_eq_left (ht i hi)
      rw [max_eq_left hb, max_eq_left (hb.trans huv), he, mul_one]
      exact le_of_eq (by ring)
    · push Not at ht
      obtain ⟨i, hi, hvi⟩ := ht
      have he : noHit v x = 0 := prod_eq_zero hi (ite_eq_right (not_lt.mpr hvi))
      rw [he, mul_zero, add_zero]
      exact max_le_max huv le_rfl
  rw [← noHit_eq a ha L N v]
  refine le_trans (le_of_eq ?_) h
  simp only [floorValue, I, joint, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Lower survival estimate for `k` intermediate prices at or above a
threshold, with the jackpot included separately in `stay`. -/
def survival (k : ℕ) : ℕ :=
  ((Block.mk (stay k) 0 0 0 0 0 0).jump 27 (10^8)).f

theorem survival_le {k : ℕ} (hm : val (stay k) ≤ miss L v) :
    val (survival k) ≤ miss L v ^ (10^8 : ℕ) := by
  refine le_trans ?_ (pow_le_pow_left₀ (nn _) hm _)
  exact Block.jump_le ⟨stay k, 0, 0, 0, 0, 0, 0⟩ (bits := 27) (by decide)

/-- Read the price list in thousandths. Each step records a lower bound
on the probability of missing the next price in a single draw. The last
entry is the jackpot, so the length of the tail counts the intermediate
prices at or above this level. -/
def Ready (L : Law) : ℕ → List ℕ → Prop
  | _, [] => True
  | b, z :: zs => b ≤ z ∧ (∀ w ∈ zs, z ≤ w) ∧
      val (stay zs.length) ≤ miss L (unit 1000 z) ∧ Ready L z zs

/-- Start at the top price and subtract lower bounds on the increases
from raising the floor, in units of one thousandth divided by `scale`. -/
def cap : ℕ → List ℕ → ℕ
  | b, [] => b * scale
  | b, z :: zs => cap z zs - (z - b) * survival zs.length

theorem cap_step {b z : ℕ} (hz : b ≤ z) (zs : List ℕ) :
    val (cap z zs) / 1000 ≤ val (cap b (z :: zs)) / 1000 +
      (unit 1000 z - unit 1000 b) * val (survival zs.length) := by
  have h : cap z zs ≤ cap b (z :: zs) + (z - b) * survival zs.length := by
    rw [cap]
    omega
  refine le_trans (div_le_div_of_nonneg_right (unit_mono (S := scale) h)
    (by norm_num : (0 : ℝ) ≤ 1000)) ?_
  unfold val unit
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hz]
  push_cast
  exact le_of_eq (by ring)

/-- Evaluate the floor bound using only the support and single-draw
survival inequalities. -/
theorem cap_sound (ha : 0 ≤ a) {b : ℕ} {zs : List ℕ} (hb : a ≤ unit 1000 b)
    (hs : ∀ t ∈ L.support, t ≤ unit 1000 b ∨ t ∈ zs.map (unit 1000)) (hr : Ready L b zs) :
    floorValue a ha L (10^8) (unit 1000 b) ≤ val (cap b zs) / 1000 := by
  induction zs generalizing b with
  | nil =>
    refine le_trans (top ha hb ?_) ?_
    · simpa using hs
    · norm_num [cap, val, unit, scale]
  | cons z zs ih =>
    obtain ⟨hz, hz', hm, hr⟩ := hr
    have h := unit_mono (S := 1000) hz
    have gap : ∀ t ∈ L.support, t < unit 1000 z → t ≤ unit 1000 b := by
      intro t ht hlt
      rcases hs t ht with h₀ | h₀
      · exact h₀
      rw [List.mem_map] at h₀
      obtain ⟨w, hw, rfl⟩ := h₀
      refine False.elim (not_le.mpr hlt (unit_mono ?_))
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_rfl
      · exact hz' w hw
    have hs' : ∀ t ∈ L.support, t ≤ unit 1000 z ∨ t ∈ zs.map (unit 1000) := by
      intro t ht
      rcases hs t ht with h₀ | h₀
      · exact Or.inl (h₀.trans h)
      rw [List.map_cons, List.mem_cons] at h₀
      exact h₀.imp_left Eq.le
    have hl := lift_floor (N := 10^8) ha hb h gap
    have hu := (ih (hb.trans h) hs' hr).trans (cap_step hz zs)
    exact le_of_add_le_add_right ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (survival_le hm) (sub_nonneg.mpr h))).trans
        (hl.trans hu))

/-- All possible levels above the sure offer, ending with the jackpot. -/
def levels : List ℕ := prices ++ [10^19]

private theorem supports :
    ∀ t ∈ draw.support, t ≤ unit 1000 822 ∨ t ∈ levels.map (unit 1000) := by
  intro t ht
  change t ∈ insert 0 (insert (10^16) profile.vs.toFinset) at ht
  rw [prices_eq, mem_insert, mem_insert, List.mem_toFinset] at ht
  rw [levels, List.map_append, List.mem_append]
  rcases ht with rfl | rfl | ht
  · exact Or.inl (by norm_num [unit])
  · exact Or.inr (Or.inr (by norm_num [unit]))
  · exact Or.inr (Or.inl ht)

set_option maxHeartbeats 1500000 in
private theorem ready : Ready draw 822 levels := by
  norm_num [levels, prices, Ready, miss, draw, Profile.mean_eq, prices_eq, rate_eq,
    total, stay, val, scale, unit]

private theorem check_cap : cap 822 levels ≤ 1992992226 * 10^18 := by
  decide +kernel

/-- Upper bound on the expected maximum for the barrier instance. -/
theorem benchmark_upper : prophet instance8 ≤ 1992992226 / 10^9 := by
  have h : profile.a = unit 1000 822 := by norm_num [sure_eq, unit]
  have hu := cap_sound profile.base h.le supports ready
  have h' := hu.trans (div_le_div_of_nonneg_right (unit_mono (S := scale) check_cap)
    (by norm_num))
  rw [← h, floorValue_price] at h'
  refine h'.trans ?_
  norm_num [unit, scale]

end ProphetSeparation.Conflict
