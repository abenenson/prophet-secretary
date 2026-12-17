module

public import ProphetSeparation.Online.Phase.Budget
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit count for conditional-mean decisions

Each dyadic phase uses one additive residue. The number of phases and the
identity alphabet both depend only on the requested accuracy. Theorem
`directBits_le` bounds the total number of writable bits.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Direct

open Real Phase.Growth

/-- Upper bound on the number of phases, with internal accuracy η. -/
def phases (η : ℝ) := 10 + 8 * Nat.clog 2 ⌈1 / η⌉₊

/-- Tail multiplier for a phase floor. -/
def tests (η : ℝ) := 20 * phases η

/-- Light-label gain tolerance. -/
def tolerance (η : ℝ) := η / (16 * tests η * phases η)

/-- Size bound on the designated alphabet. -/
def names (η : ℝ) :=
  ⌈12 * (tests η : ℝ) * (phases η + 1) * (1 / η)^7 / tolerance η⌉₊

/-- Number of remaining designated labels a residue must distinguish. -/
def capacity (η : ℝ) :=
  ⌈32 * (tests η : ℝ) * (phases η + 1) / tolerance η + 2 * tests η⌉₊

/-- Bit length sufficient for a single residue. -/
def width (η : ℝ) := 2 * capacity η * Nat.clog 2 (names η + 2) + 1

/-- Writable bit budget, excluding fixed tables. -/
def directBits (ε : ℝ) := phases (ε / 100) * width (ε / 100)

theorem phases_pos (η : ℝ) : 0 < phases η := by unfold phases; omega

theorem tests_pos (η : ℝ) : 0 < tests η := Nat.mul_pos (by decide) (phases_pos η)

theorem tolerance_pos {η : ℝ} (hη : 0 < η) : 0 < tolerance η := by
  have := phases_pos η
  have := tests_pos η
  unfold tolerance
  positivity

private theorem phases_le {X L η : ℝ} (hx : 1 ≤ X) (hl : L = 1 + log X)
    (h : 1 / η = 100 * X) : (phases η : ℝ) + 1 ≤ 2000 * L := by
  have hL : 1 ≤ L := by linarith [log_nonneg hx]
  have hp := zero_lt_one.trans_le hx
  unfold phases
  rw [h]
  push_cast
  have ha : 1 < ⌈100 * X⌉₊ := by
    exact_mod_cast (show (1 : ℝ) < ⌈100 * X⌉₊ from
      lt_of_lt_of_le (by linarith) (Nat.le_ceil _))
  have hb : (2 : ℝ) ^ (Nat.clog 2 ⌈100 * X⌉₊).pred < (⌈100 * X⌉₊ : ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 ha
  have hc := log_le_log (by positivity) (hb.le.trans
    (show (⌈100 * X⌉₊ : ℝ) ≤ 101 * X by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * X)]))
  rw [log_pow, log_mul (by norm_num) hp.ne'] at hc
  have hd := mul_le_mul_of_nonneg_left half_log_two
    (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 ⌈100 * X⌉₊).pred)
  rw [Nat.pred_eq_sub_one, Nat.cast_sub (Nat.clog_pos (by decide) ha), Nat.cast_one] at hd hc
  linarith only [hd, hc, hl, hL, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101)]

set_option maxHeartbeats 800000 in
private theorem bits_bound {X L η : ℝ} (hx : 1 ≤ X) (hl : L = 1 + log X)
    (hη : 0 < η) (h : 1 / η = 100 * X) :
    ((phases η * width η : ℕ) : ℝ) ≤ 10^30 * X * L^6 := by
  have hL : 1 ≤ L := by linarith [log_nonneg hx]
  have hp := zero_lt_one.trans_le hx
  have hq := zero_lt_one.trans_le hL
  have hph := phases_le hx hl h
  have hph' : (phases η : ℝ) ≤ 2000 * L := by linarith
  have ht : (tests η : ℝ) ≤ 40000 * L := by unfold tests; push_cast; linarith
  have htau := tolerance_pos hη
  have hi : (tolerance η)⁻¹ ≤ 16 * (40000 * L) * (2000 * L) * (100 * X) := by
    unfold tolerance
    rw [inv_div, div_eq_mul_inv, ← one_div η, h]
    gcongr
  have hN : (↑(names η + 2) : ℝ) ≤ 10^50 * X^8 * L^4 := by
    unfold names
    rw [div_eq_mul_inv, h, Nat.cast_add, Nat.cast_ofNat]
    have ha : 12 * (tests η : ℝ) * (phases η + 1) * (100 * X)^7 * (tolerance η)⁻¹ ≤
        12 * (40000 * L) * (2000 * L) * (100 * X)^7 *
          (16 * (40000 * L) * (2000 * L) * (100 * X)) := by gcongr
    refine (add_le_add_left (Nat.ceil_lt_add_one (by positivity)).le _).trans ?_
    linarith only [ha, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 8) hx)
      (one_le_pow₀ (n := 4) hL)]
  have hn := Phase.Growth.clog hx hl _ (expand hx hL (by decide) (by decide) hN)
  have hk : (capacity η : ℝ) ≤ 10^22 * X * L^4 := by
    unfold capacity
    rw [div_eq_mul_inv]
    have ha : 32 * (tests η : ℝ) * (phases η + 1) * (tolerance η)⁻¹ + 2 * tests η ≤
        32 * (40000 * L) * (2000 * L) * (16 * (40000 * L) * (2000 * L) * (100 * X)) +
          2 * (40000 * L) := by gcongr
    have hb : L ≤ X * L^4 :=
      by
        calc
          L = L^1 := by ring
          _ ≤ L^4 := pow_le_pow_right₀ hL (by decide)
          _ ≤ _ := le_mul_of_one_le_left (by positivity) hx
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    linarith only [ha, hb, hL]
  unfold width
  push_cast
  have ha : 1 ≤ X * L^5 := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hL)
  calc
    _ ≤ 2000 * L * (2 * (10^22 * X * L^4) * (1000 * L) + 1) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ha hq.le, hq]

/-- The writable memory is near-linear in inverse accuracy. -/
theorem directBits_le {ε : ℝ} (he : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (directBits ε : ℝ) ≤ 10^30 * (1 / ε) * (1 + log (1 / ε))^6 := by
  have hp := he.1
  exact bits_bound ((one_le_div hp).mpr he.2.le) rfl
    (by positivity : 0 < ε / 100) (by rw [div_div_eq_mul_div]; ring)

end ProphetSeparation.Online.Direct
