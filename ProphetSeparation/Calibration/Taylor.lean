module

public import ProphetSeparation.Calibration.QuadraticTest
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Taylor enclosures for the exponential mean

The quotient at zero is treated through the polynomial, without dividing
by the log parameter. A geometric bound on the remainder suffices.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Quadratic

open Finset

/-- Taylor lower polynomial for the exponential mean. -/
def poly (x : ℝ) : ℝ := ∑ j ∈ range 15, x ^ j / (j + 1).factorial

/-- Lower endpoint of a parameter interval. -/
def node (i : ℕ) : ℝ := i / 8192

/-- Lower enclosure for a grid interval. -/
def lo (i : ℕ) : ℝ := numerator i / (denominator : ℝ)

/-- Upper enclosure for a grid interval. -/
def hi (i : ℕ) : ℝ := ((numerator (i+1) + (i+1)^15 : ℕ) : ℝ) / denominator

private theorem poly_expand (x : ℝ) :
    poly x = x ^ 0 / 1 +
      x ^ 1 / 2 +
      x ^ 2 / 6 +
      x ^ 3 / 24 +
      x ^ 4 / 120 +
      x ^ 5 / 720 +
      x ^ 6 / 5040 +
      x ^ 7 / 40320 +
      x ^ 8 / 362880 +
      x ^ 9 / 3628800 +
      x ^ 10 / 39916800 +
      x ^ 11 / 479001600 +
      x ^ 12 / 6227020800 +
      x ^ 13 / 87178291200 +
      x ^ 14 / 1307674368000 := by
  norm_num [poly, sum_range_succ, Nat.factorial]

set_option maxHeartbeats 5000000 in
theorem lo_eq (i : ℕ) : lo i = poly (node i) := by
  rw [poly_expand]
  unfold lo denominator numerator node
  push_cast
  generalize (i : ℝ) = x
  ring

theorem hi_eq (i : ℕ) :
    hi i = poly (node (i + 1)) + 2 * node (i+1) ^ 15 / (Nat.factorial 16 : ℝ) := by
  rw [← lo_eq]
  rw [show Nat.factorial 16 = 20922789888000 by decide +kernel]
  simp only [hi, lo, node, denominator, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem poly_zero : poly 0 = 1 := by
  rw [poly, sum_eq_single_of_mem 0 (by simp)]
  · norm_num
  · intro j _ hj
    simp [zero_pow hj]

theorem poly_mono : MonotoneOn poly (Set.Ici 0) := by
  intro x hx y _ h
  exact sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h i)
    (Nat.cast_nonneg _)

theorem poly_mul (x : ℝ) :
    1 + x * poly x = ∑ j ∈ range 16, x ^ j / j.factorial := by
  rw [show 16 = 15 + 1 from rfl, sum_range_succ', poly, mul_sum, add_comm]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  congr 1
  exact sum_congr rfl fun j _ ↦ by rw [pow_succ', mul_div_assoc]

theorem poly_lower {k j : ℝ} (hk : 0 < k) (hj : k * j = Real.exp k - 1) :
    poly k ≤ j := by
  have he := Real.sum_le_exp_of_nonneg hk.le 16
  rw [← poly_mul] at he
  apply le_of_mul_le_mul_left _ hk
  linarith

theorem poly_upper {k j : ℝ} (hk : 0 < k) (hu : k ≤ 2) (hj : k * j = Real.exp k - 1) :
    j ≤ poly k + 2 * k ^ 15 / (Nat.factorial 16 : ℝ) := by
  have he : |Real.exp k - ∑ m ∈ range 16, k ^ m / m.factorial| ≤
      |k| ^ 16 / (Nat.factorial 16 : ℝ) * 2 := by
    have hc : ‖(k : ℂ)‖ / ((16 : ℕ).succ : ℝ) ≤ 1 / 2 := by
      norm_num [abs_of_pos hk]
      linarith
    have hs := Complex.exp_bound' (x := k) (n := 16) hc
    convert hs using 1 <;> norm_cast
  rw [abs_of_pos hk, ← poly_mul] at he
  apply le_of_mul_le_mul_left _ hk
  linarith only [hj, (abs_le.mp he).2]

theorem node_nonneg (i : ℕ) : 0 ≤ node i := by unfold node; positivity

theorem one_le_lo (i : ℕ) : 1 ≤ lo i := by
  rw [lo_eq, ← poly_zero]
  exact poly_mono le_rfl (node_nonneg i) (node_nonneg i)

private theorem end_lt : 37 / 20 < lo 9225 := by
  have hd : (0 : ℝ) < denominator := by exact_mod_cast (show 0 < denominator by decide +kernel)
  rw [lo, div_lt_div_iff₀ (by norm_num) hd]
  exact_mod_cast (show 37 * denominator < numerator 9225 * 20 by decide +kernel)

/-- Enclose the real exponential mean in one of the tested intervals. -/
theorem enclose {k j : ℝ} (hk : 0 ≤ k) (hj : k * j = Real.exp k - 1)
    (hz : k = 0 → j = 1) (hmax : j ≤ 37 / 20) :
    ∃ i < 9225, node i ≤ k ∧ lo i ≤ j ∧ j ≤ hi i := by
  have hl : poly k ≤ j := by
    rcases hk.eq_or_lt with h | h
    · rw [hz h.symm, ← h, poly_zero]
    exact poly_lower h hj
  have hu : k < node 9225 := by
    by_contra! h
    have hf := end_lt
    rw [lo_eq] at hf
    exact hf.not_ge ((poly_mono (node_nonneg _) hk h).trans (hl.trans hmax))
  let i := ⌊8192 * k⌋₊
  have ha : node i ≤ k := (div_le_iff₀' (by norm_num : (0 : ℝ) < 8192)).mpr
    (Nat.floor_le (by positivity))
  have hb : k ≤ node (i+1) := by
    simp only [node, Nat.cast_add, Nat.cast_one]
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 8192)).mpr (Nat.lt_floor_add_one _).le
  refine ⟨i, ?_, ha, ?_, ?_⟩
  · have hi := ha.trans_lt hu
    unfold node at hi
    exact_mod_cast ((div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 8192)).mp hi)
  · rw [lo_eq]
    exact (poly_mono (node_nonneg _) hk ha).trans hl
  · rw [hi_eq]
    have ht : j ≤ poly k + 2 * k ^ 15 / (Nat.factorial 16 : ℝ) := by
      rcases hk.eq_or_lt with h | h
      · rw [hz h.symm, ← h, poly_zero]
        norm_num
      exact poly_upper h (hu.le.trans (by norm_num [node])) hj
    exact ht.trans (add_le_add (poly_mono hk (node_nonneg _) hb)
      (div_le_div_of_nonneg_right (by gcongr) (Nat.cast_nonneg _)))

end ProphetSeparation.Calibration.Quadratic
