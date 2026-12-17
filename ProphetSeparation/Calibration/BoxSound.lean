module

public import ProphetSeparation.Calibration.SignedRound
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval arithmetic is outward

Enclosing both endpoints of a linear function encloses its
whole range. Apply this fact twice for signed products.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

namespace Box

def Fits (a : Box) (x : ℝ) : Prop :=
  a.ok = true → x ∈ Icc (value a.lo) (value a.hi)

variable {a b : Box} {x y l u : ℝ}

theorem point_fits (i : ℤ) : (point i).Fits (value i) := fun _ ↦ ⟨le_rfl, le_rfl⟩

theorem nat_fits (i : ℕ) : (point i).Fits (val i) := by
  rw [← value_nat]
  exact point_fits i

theorem span_fits {i j : ℕ} (h : x ∈ Icc (val i) (val j)) : (span i j).Fits x := by
  intro _
  simpa only [span, value_nat] using h

theorem num (n : ℕ) : (OfNat.ofNat n : Box).Fits (n : ℝ) := by
  have h := nat_fits (n * scale)
  rw [show val (n * scale) = n by simp [val, scale_pos.ne']] at h
  exact h

theorem Fits.hull {w z : ℝ} (ha : a.Fits w) (hb : b.Fits z)
    (hw : w ≤ x) (hz : x ≤ z) : (a.hull b).Fits x := by
  intro h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(value_mono (min_le_left _ _)).trans ((ha h₁).1.trans hw),
    hz.trans ((hb h₂).2.trans (value_mono (le_max_right _ _)))⟩

theorem Fits.add (ha : a.Fits x) (hb : b.Fits y) : (a + b).Fits (x + y) := by
  intro h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  change _ ∈ Icc (value (a.lo + b.lo)) (value (a.hi + b.hi))
  rw [value_add, value_add]
  exact ⟨add_le_add (ha h₁).1 (hb h₂).1, add_le_add (ha h₁).2 (hb h₂).2⟩

theorem Fits.neg (ha : a.Fits x) : (-a).Fits (-x) := by
  intro h
  change _ ∈ Icc (value (-a.hi)) (value (-a.lo))
  rw [value_neg, value_neg]
  exact ⟨neg_le_neg (ha h).2, neg_le_neg (ha h).1⟩

theorem Fits.sub (ha : a.Fits x) (hb : b.Fits y) : (a - b).Fits (x - y) := by
  rw [sub_eq_add_neg x]
  exact ha.add hb.neg

theorem linear {r s : ℝ} (hx : x ∈ Icc r s) (hr : r * y ∈ Icc l u) (hs : s * y ∈ Icc l u) :
    x * y ∈ Icc l u := by
  rcases le_total 0 y with h | h
  · exact ⟨hr.1.trans (mul_le_mul_of_nonneg_right hx.1 h),
      (mul_le_mul_of_nonneg_right hx.2 h).trans hs.2⟩
  exact ⟨hs.1.trans (mul_le_mul_of_nonpos_right hx.2 h),
    (mul_le_mul_of_nonpos_right hx.1 h).trans hr.2⟩

theorem prod_round {i j k m : ℤ} (hl : i ≤ k * m) (hu : k * m ≤ j) :
    value k * value m ∈ Icc (value (i / scale)) (value (-(-j / scale))) := by
  have hs : 0 < (scale : ℤ) := by decide
  rw [← value_product]
  exact ⟨(value_down i hs).trans (div_le_div_of_nonneg_right (value_mono hl) (by positivity)),
    (div_le_div_of_nonneg_right (value_mono hu) (by positivity)).trans (value_up j hs)⟩

theorem Fits.mul (ha : a.Fits x) (hb : b.Fits y) : (a * b).Fits (x * y) := by
  intro h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  apply linear (ha h₁) <;> rw [mul_comm] <;> apply linear (hb h₂)
  all_goals
    rw [mul_comm]
    apply prod_round <;> simp [low, high, min_le_iff, le_max_iff]

theorem Fits.inv (ha : a.Fits x) : a.recip.Fits x⁻¹ := by
  intro h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have hl : 0 < a.lo := of_decide_eq_true h₂
  have hx := (value_pos hl).trans_le (ha h₁).1
  have hu : 0 < a.hi := by
    by_contra! hh
    exact hx.not_ge ((ha h₁).2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh)
      scale_pos.le))
  refine ⟨(value_down _ hu).trans ?_, le_trans ?_ (value_up _ hl)⟩
  · rw [value_recip hu]
    exact inv_anti₀ hx (ha h₁).2
  rw [value_recip hl]
  exact inv_anti₀ (value_pos hl) (ha h₁).1

theorem Fits.div (ha : a.Fits x) (hb : b.Fits y) : (a / b).Fits (x / y) := by
  rw [div_eq_mul_inv x]
  exact ha.mul hb.inv

end Box

end ProphetSeparation.Calibration.Grid
