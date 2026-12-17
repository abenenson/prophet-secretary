module

public import ProphetSeparation.Sharp.Check
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of the integer checks

A linear functional of the two cubic coordinates is a cubic with
the same linear functional applied to its four controls.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Sharp

open Upper Set

/-- Read a grid entry. -/
def val (n : ℕ) : ℝ := unit S n

theorem val_add (a b : ℕ) : val (a+b) = val a + val b := unit_add ..

theorem val_mul (a b : ℕ) : val (a*b) = a * val b := by
  simp [val, unit, mul_div_assoc]

theorem val_nn (n : ℕ) : 0 ≤ val n := by unfold val unit; positivity

@[simp] theorem val_zero : val 0 = 0 := by simp [val, unit]
@[simp] theorem val_S : val S = 1 := by norm_num [val, unit, S]

private theorem positive_term (w v y : ℕ) :
    max (val w * val v - val y) 0 = ((w*v-y*S : ℕ) : ℝ) / (S:ℝ)^2 := by
  have h : val w * val v - val y = ((w*v : ℕ) - (y*S : ℕ) : ℝ) / (S:ℝ)^2 := by
    have hs : 0 < S := by decide
    unfold val unit
    push_cast
    field_simp
  rw [h]
  rcases le_total (y*S) (w*v) with hp | hp
  · rw [Nat.cast_sub hp, max_eq_left (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hp))
      (by positivity))]
  · rw [Nat.sub_eq_zero_of_le hp, Nat.cast_zero, zero_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hp))
        (by positivity))]

theorem named_eq (w y : ℕ) (L : List (ℕ × ℕ)) :
    weigh (fun v ↦ max (val w * v - val y) 0) L =
      (namedSum w y L : ℝ) / (10000000000 * (S : ℝ)^2) := by
  induction L with
  | nil => simp [weigh, namedSum]
  | cons z L ih =>
    rcases z with ⟨v,p⟩
    rw [weigh, namedSum, ih, show unit S v = val v from rfl, positive_term,
      Nat.cast_add, Nat.cast_mul, add_div]
    congr 1
    simp only [unit, S]
    push_cast
    ring

/-- Bounds on the prices and trigger densities at one date. -/
structure Rates where
  C : ℝ
  P : ℝ
  G : ℝ
  R : ℝ
  F : ℝ
  nn : 0 ≤ C
  core : ∀ w y : ℝ, 0 ≤ w → 0 ≤ y →
    w*P - y*G ≤ C * (100000000 / 99999999 * gain D.p D.vs w y)
  mark : ∀ w y : ℝ, 0 ≤ w → 0 ≤ y →
    w*R - y*F ≤ weigh (fun v ↦ max (w*v-y) 0) marks

namespace Rates

/-- Linear test against the actual activities of all labels. -/
def cost (r : Rates) (k b w y z : ℝ) : ℝ :=
  k*w*r.P - (k*y+10*z)*r.G + 10*r.C*(w*r.R-y*r.F) + k*D.a*b*r.C

theorem price_bound (r : Rates) (k b w y z : ℕ) :
    r.cost k b (val w) (val y) (val z) ≤
      r.C * ((rhs k b w y z : ℝ) / ((den:ℝ)*S^2)) := by
  have h := r.core (val (k*w)) (val (k*y+10*z)) (val_nn _) (val_nn _)
  have eq : gain D.p D.vs (val (k*w)) (val (k*y+10*z)) =
      (grid.rhs (k*w) (k*y+10*z) 0 : ℝ) / (40*(S:ℝ)^2) := by
    have he := grid.rhs_eq valid (k*w) (k*y+10*z) 0
    rw [show unit grid.S 0 = 0 by simp [unit], add_zero] at he
    exact he
  rw [eq, val_add, val_mul, val_mul, val_mul, Nat.cast_ofNat] at h
  have e := r.mark (val w) (val y) (val_nn _) (val_nn _)
  rw [named_eq] at e
  refine (add_le_add (add_le_add h (mul_le_mul_of_nonneg_left e
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) r.nn))) le_rfl).trans_eq ?_
  rw [sure_price, rhs]
  simp only [den, A, S, N]
  push_cast
  ring

end Rates

end ProphetSeparation.Sharp
