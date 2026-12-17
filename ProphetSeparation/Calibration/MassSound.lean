module

public import ProphetSeparation.Calibration.MassTest
public import ProphetSeparation.Calibration.Rounding
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of the bin coefficients

Cast the checked rational identities once per bin. All inverse tests
then use the same cleared coefficients at every starting index.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Mass

open Set Rounding

/-- Knot coordinate. -/
def Context.z (t : Context) : ℝ := t.n / 32

/-- Trial residual. -/
def Context.a (t : Context) : ℝ := t.trial / S

/-- Tilt towards the next knot. -/
def Context.q (t : Context) : ℝ := t.tilt / 1000

/-- Potential in bin units. -/
def Context.dp (t : Context) (i : ℕ) : ℝ := t.value i / S

/-- The real parameters encoded by a token. -/
def Token.bin (a : Token) (t : Context) : Bin :=
  ⟨t.z, t.a, a.index / 128, ((a.index : ℝ) + 1) / 128, a.num / a.den, a.fraction / 1000⟩

/-- Exact identity of the curve and upper bounds on the affine charge. -/
structure Matches (a : Token) (t : Context) (B : Bin) : Prop where
  valid : B.Valid
  knot : B.z = t.z
  positive : 0 < (a.Z : ℝ)
  quadratic : (a.A : ℝ) - a.negA = a.Z * ((B.k - B.d) * B.b)
  linear : (a.B : ℝ) = a.Z * ((B.r + B.d - B.k) * B.b + (B.k - B.d) * B.c)
  offset : (a.C : ℝ) = a.Z * ((B.r + B.d - B.k) * B.c)
  base : (a.D : ℝ) = a.Z * (B.r + B.d)
  decrease : (a.L : ℝ) = a.Z * B.d
  endpoint : (a.J : ℝ) = a.Z * (B.b + B.c)
  slope : (a.V : ℝ) = a.Z * (B.b + B.k * (B.b + B.c) / B.r)
  price : (S : ℝ) * (1 + t.q * B.c) ≤ a.E
  debit : (a.Y : ℝ) ≤ S * (1 - t.q * B.b)
  zero : (a.C : ℝ) ≤ t.z * a.D

variable {a : Token} {t : Context} {B : Bin}

set_option maxHeartbeats 1200000 in
theorem matches_of_shape (hz : t.z ∈ Ioo (0 : ℝ) 1) (hi : a.index ≤ 127)
    (h : a.shape t = true) : Matches a t (a.bin t) := by
  simp only [Token.shape, Bool.and_eq_true, decide_eq_true_eq] at h
  rify at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hZ, hf⟩, hr⟩, hk⟩, hb⟩, hb'⟩, hc⟩, hA⟩,
    hB⟩, hC⟩, hD⟩, hL⟩, hJ⟩, hV⟩, hE⟩, hY⟩, h0⟩ := h
  refine ⟨⟨hz, ?_, ?_, ⟨?_, hf⟩, hr, hk, ⟨hb, hb'⟩, hc⟩,
    rfl, hZ, hA, hB, hC, hD, hL, hJ, hV, hE, hY, h0⟩
  · unfold Token.bin
    dsimp only
    positivity
  · change ((a.index : ℝ) + 1) / 128 ≤ 1
    linarith only [show (a.index : ℝ) ≤ 127 by exact_mod_cast hi]
  · change 0 ≤ (a.fraction : ℝ) / 1000
    positivity

namespace Matches

variable (h : Matches a t B)

include h

theorem den_pos {y : ℝ} (hy : y ≤ 1) : 0 < (a.D : ℝ) - a.L * y := by
  rw [h.base, h.decrease]
  have hp := mul_pos h.positive (h.valid.den_pos hy)
  unfold Bin.den at hp
  linarith only [hp]

theorem polynomial {y : ℝ} (hy : y ≤ 1) :
    ((a.D : ℝ) - a.L * y) * B.extended y =
      (a.A - (a.negA : ℝ)) * y ^ 2 + a.B * y + a.C := by
  have hp := h.valid.den_pos hy
  unfold Bin.den at hp
  rw [Bin.extended, ite_eq_left hy, Bin.curve, Bin.cap, h.base, h.decrease, h.quadratic,
    h.linear, h.offset]
  field_simp
  ring

theorem constant : B.extended 0 ≤ t.z := by
  have he := h.polynomial (y := 0) zero_le_one
  have hp := h.den_pos (y := 0) zero_le_one
  simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add] at he hp
  apply le_of_mul_le_mul_left _ hp
  rw [he, mul_comm]
  exact h.zero

theorem inverse {i x : ℕ} (he : a.inverse t.n i x = true) :
    B.extended (x / (S : ℝ)) * (min (i + 1) 128 : ℕ) ≤ B.z * 128 := by
  rw [h.knot, Context.z]
  unfold Token.inverse at he
  split at he
  · next hx =>
    have hle : (x : ℝ) / S ≤ 1 :=
      (div_le_one (by norm_num [S] : (0 : ℝ) < S)).mpr (by exact_mod_cast hx)
    have hh := (Nat.cast_le (α := ℝ)).mpr (of_decide_eq_true he)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_min, Nat.cast_one, Nat.cast_ofNat] at hh
    apply le_of_mul_le_mul_left _ (h.den_pos hle)
    rw [← mul_assoc, h.polynomial hle]
    simp only [S, Nat.cast_min, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hh ⊢
    linarith only [hh]
  · next hx =>
    have hgt := lt_of_not_ge hx
    have hle : 1 < (x : ℝ) / S :=
      (one_lt_div (by norm_num [S] : (0 : ℝ) < S)).mpr (by exact_mod_cast hgt)
    have hh := (Nat.cast_le (α := ℝ)).mpr (of_decide_eq_true he)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_min, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub hgt.le] at hh
    apply le_of_mul_le_mul_left _ h.positive
    rw [Bin.extended_one _ hle, ← mul_assoc, mul_add, ← h.endpoint,
      ← mul_assoc, ← h.slope]
    simp only [S, Nat.cast_min, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hh ⊢
    linarith only [hh]

theorem step {i x k : ℕ} (he : a.step t i x k = true) :
    (k : ℝ) * B.unitCost t.q (x / S) ≤ t.dp i - t.dp (i - k) := by
  have hh := (Nat.cast_le (α := ℝ)).mpr (of_decide_eq_true he)
  simp only [Nat.cast_mul, Nat.cast_add] at hh
  have hu := mul_le_mul_of_nonneg_left h.price (Nat.cast_nonneg (α := ℝ) k)
  have hl := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.debit (Nat.cast_nonneg (α := ℝ) k))
    (Nat.cast_nonneg (α := ℝ) x)
  unfold Bin.unitCost Context.dp
  simp only [S, Nat.cast_ofNat] at hh hu hl ⊢
  linarith only [hh, hu, hl]

end Matches

theorem Token.edges_spec {j : ℕ} (h : a.edges t j = true) {i : ℕ} (hi : i < j) :
    a.edge t (a.index + i) = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [Token.edges, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 hl

theorem Token.certified (hz : t.z ∈ Ioo (0 : ℝ) 1) (ha : a.index ≤ 127)
    (h : a.valid t = true) : (a.bin t).Valid ∧ Certified (a.bin t) t.q t.dp a.index := by
  rw [Token.valid, Bool.and_eq_true] at h
  have hm := matches_of_shape hz ha h.1
  refine ⟨hm.valid, ?_⟩
  intro i hi
  by_cases hh : a.index ≤ i
  · have he := Token.edges_spec h.2 (i := i - a.index) (by omega)
    rw [Nat.add_sub_of_le hh, Token.edge] at he
    simp only [Bool.and_eq_true] at he
    refine ⟨_, by positivity, hm.inverse he.1.1, ?_⟩
    intro j hj hu
    have hj' : j ≤ i := by omega
    rw [← Nat.cast_sub hj']
    suffices a.step t i (Grid.digit 40 a.roots (i - a.index)) (i - j) = true by
      simpa only [Nat.sub_sub_self hj'] using hm.step this
    rcases show i - j = a.index ∨ i - j = a.index + 1 by omega with h0 | h1
    · rw [h0]
      exact he.1.2
    · rw [h1]
      simpa only [ite_eq_left (show a.index < i by omega)] using he.2
  · refine ⟨0, le_rfl, ?_, fun j hj _ ↦ False.elim (by omega)⟩
    rw [hm.knot]
    exact (mul_le_mul_of_nonneg_right hm.constant (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right (i + 1) 128) hz.1.le)

end ProphetSeparation.Calibration.Mass
