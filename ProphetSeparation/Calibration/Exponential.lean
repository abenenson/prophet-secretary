module

public import ProphetSeparation.Calibration.ShapeTest
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed exponential bounds for shape iteration
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Shape

open Set Mass

/-- Convert a scaled natural to a real number. -/
def val (n : ℕ) : ℝ := n / S

theorem val_nonneg (n : ℕ) : 0 ≤ val n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem val_mono : Monotone val :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem div_down (x d : ℕ) : ((x / d : ℕ) : ℝ) * d ≤ x := by
  exact_mod_cast Nat.div_mul_le_self x d

theorem div_up (x d : ℕ) (hd : 0 < d) : (x : ℝ) ≤ (Grid.up x d : ℝ) * d := by
  have h := Nat.lt_div_mul_add (a := x + (d-1)) hd
  have he : x ≤ Grid.up x d * d := by unfold Grid.up; omega
  exact_mod_cast he

theorem high_pos : 0 < (high : ℝ) := by norm_num [high]

theorem scale_pos : 0 < (S : ℝ) := by norm_num [S]

private theorem sq_bound (j x : ℕ) :
    (squares j x : ℝ) / high ≤ ((x : ℝ) / high) ^ (2 ^ j) := by
  induction j with
  | zero => simp [squares]
  | succ j ih =>
    rw [squares, pow_succ, pow_mul]
    have hd := div_down (squares j x * squares j x) high
    rw [Nat.cast_mul] at hd
    refine le_trans ?_ (pow_le_pow_left₀
      (div_nonneg (Nat.cast_nonneg _) high_pos.le) ih 2)
    have hp := high_pos
    field_simp
    linarith

private theorem exp_base {x : ℕ} {y : ℝ} (h : (x : ℝ) / high ≤ y / 1048576 + 1) :
    val (squares 20 x * S / high) ≤ Real.exp y := by
  have hd := div_down (squares 20 x * S) high
  rw [Nat.cast_mul] at hd
  have he := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) high_pos.le)
    (h.trans (Real.add_one_le_exp _)) (2 ^ 20)
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  rw [show 1048576 * (y / 1048576) = y by ring] at he
  apply le_trans _ ((sq_bound 20 x).trans he)
  exact (div_le_div_iff₀ scale_pos high_pos).mpr hd

/-- Directed squaring is a lower bound on the positive exponential. -/
theorem growth_le (x : ℕ) : val (growth x) ≤ Real.exp (val x) := by
  apply exp_base
  have hd := div_down (x * high) (S * 1048576)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul] at hd
  rw [Nat.cast_add, div_le_iff₀ high_pos]
  unfold val
  norm_num [S, high] at hd ⊢
  linarith

/-- Directed squaring is a lower bound on the negative exponential. -/
theorem decay_le (x : ℕ) : val (decay x) ≤ Real.exp (-val x) := by
  unfold decay
  by_cases h : Grid.up (x * high) (S * 1048576) ≤ high
  · apply exp_base
    have hd := div_up (x * high) (S * 1048576) (by decide)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hd
    rw [Nat.cast_sub h, div_le_iff₀ high_pos]
    unfold val
    norm_num [S, high] at hd ⊢
    linarith
  · have he : squares 20 0 = 0 := by decide +kernel
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), he, zero_mul, Nat.zero_div]
    simpa [val] using (Real.exp_pos (-val x)).le

end ProphetSeparation.Calibration.Shape
