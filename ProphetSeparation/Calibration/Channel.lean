module

public import ProphetSeparation.Calibration.Bend
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seven moment integrands and their directed samples

A single quadrature argument works for all seven moments.
Each fixed-point multiplication is rounded in the same direction
as the initial reciprocal.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Slice

/-- The seven moment coordinates carried by a vertex. -/
inductive Channel where
  | w | j | k | m | n | k4 | n4

namespace Channel

/-- Read one integer sample. -/
def read : Channel → Moments → ℕ
  | w => Moments.w
  | j => Moments.j
  | k => Moments.k
  | m => Moments.m
  | n => Moments.n
  | k4 => Moments.k4
  | n4 => Moments.n4

/-- The real quantity at one sample point. -/
def eval : Channel → ℝ → ℝ → ℝ
  | w, h, _ => h
  | j, h, _ => h ^ 2
  | k, h, _ => h ^ 3
  | m, h, d => h ^ 2 * d
  | n, h, d => h ^ 3 * d
  | k4, h, _ => h ^ 4
  | n4, h, d => h ^ 4 * d

/-- The integrand along a slice with the nominal tariff. -/
def integrand (a : Channel) (s : Slice) (z : ℝ) :=
  a.eval (s.h z) (s.tail costCurve z)

variable {s : Slice} {p T F u v : ℕ} {h d x y : ℝ}

theorem cont (a : Channel) (hs : s.Valid) : Continuous (a.integrand s) := by
  have hc := s.tail_cont cost_cont
  cases a with
  | w => exact hs.h_cont
  | j => exact hs.h_cont.pow 2
  | k => exact hs.h_cont.pow 3
  | m => exact (hs.h_cont.pow 2).mul hc
  | n => exact (hs.h_cont.pow 3).mul hc
  | k4 => exact hs.h_cont.pow 4
  | n4 => exact (hs.h_cont.pow 4).mul hc

theorem chord (a : Channel) (hs : s.Valid) : Chord (a.integrand s) 0 s.L := by
  cases a with
  | w => exact chord_of_convex hs.h_convex
  | j => exact hs.power_chord 2
  | k => exact hs.power_chord 3
  | m => exact hs.cost_chord 2
  | n => exact hs.cost_chord 3
  | k4 => exact hs.power_chord 4
  | n4 => exact hs.cost_chord 4

theorem lower_mul (hx : val u ≤ x) (hy : val v ≤ y) :
    val (u * v / scale) ≤ x * y :=
  (mul_down u v).trans (mul_le_mul hx hy (val_nonneg _) ((val_nonneg _).trans hx))

theorem upper_mul (hx : x ≤ val u) (hy : y ≤ val v) (hy' : 0 ≤ y) :
    x * y ≤ val (up (u * v) scale) :=
  (mul_le_mul hx hy hy' (val_nonneg _)).trans (mul_up u v)

theorem lower_channels (a : Channel) {v : Moments} (hw : val v.w ≤ h)
    (hj : val v.j ≤ h ^ 2) (hk : val v.k ≤ h ^ 3)
    (hm : val v.m ≤ h ^ 2 * d) (hn : val v.n ≤ h ^ 3 * d)
    (hl : val v.k4 ≤ h ^ 4) (hr : val v.n4 ≤ h ^ 4 * d) :
    val (a.read v) ≤ a.eval h d := by
  cases a with
  | w => exact hw
  | j => exact hj
  | k => exact hk
  | m => exact hm
  | n => exact hn
  | k4 => exact hl
  | n4 => exact hr

theorem upper_channels (a : Channel) {v : Moments} (hw : h ≤ val v.w)
    (hj : h ^ 2 ≤ val v.j) (hk : h ^ 3 ≤ val v.k)
    (hm : h ^ 2 * d ≤ val v.m) (hn : h ^ 3 * d ≤ val v.n)
    (hl : h ^ 4 ≤ val v.k4) (hr : h ^ 4 * d ≤ val v.n4) :
    a.eval h d ≤ val (a.read v) := by
  cases a with
  | w => exact hw
  | j => exact hj
  | k => exact hk
  | m => exact hm
  | n => exact hn
  | k4 => exact hl
  | n4 => exact hr

/-- The multiplication chain with the initial reciprocal left abstract. -/
def chain (divide : ℕ → ℕ → ℕ) (H F : ℕ) : Moments :=
  let J := divide (H * H) scale
  let K := divide (H * J) scale
  let U := divide (H * K) scale
  ⟨H, J, K, divide (J * F) scale, divide (K * F) scale, U, divide (U * F) scale⟩

theorem chain_lower (a : Channel) (hh : val u ≤ h) (hd : val F ≤ d) :
    val (a.read (chain Nat.div u F)) ≤ a.eval h d := by
  have h₂ := (lower_mul hh hh).trans_eq (sq h).symm
  have h₃ := (lower_mul hh h₂).trans_eq (pow_succ' h 2).symm
  have h₄ := (lower_mul hh h₃).trans_eq (pow_succ' h 3).symm
  apply a.lower_channels <;> simp only [chain]
  · exact hh
  · exact h₂
  · exact h₃
  · exact lower_mul h₂ hd
  · exact lower_mul h₃ hd
  · exact h₄
  · exact lower_mul h₄ hd

theorem chain_upper (a : Channel) (hh : h ≤ val u)
    (hd : d ≤ val F) (hh₀ : 0 ≤ h) (hd₀ : 0 ≤ d) :
    a.eval h d ≤ val (a.read (chain up u F)) := by
  have h₂ := (sq h).trans_le (upper_mul hh hh hh₀)
  have h₃ := (pow_succ' h 2).trans_le (upper_mul hh h₂ (sq_nonneg _))
  have h₄ := (pow_succ' h 3).trans_le (upper_mul hh h₃ (pow_nonneg hh₀ _))
  apply a.upper_channels <;> simp only [chain]
  · exact hh
  · exact h₂
  · exact h₃
  · exact upper_mul h₂ hd hd₀
  · exact upper_mul h₃ hd hd₀
  · exact h₄
  · exact upper_mul h₄ hd hd₀

theorem sample_chain (b : Bool) (p T F : ℕ) :
    sample b p T F = chain (if b then up else Nat.div)
      ((if b then up else Nat.div) (scale * scale * scale) (scale * scale - p * T)) F :=
  rfl

theorem div_eq (m n : ℕ) : Nat.div m n = m / n := rfl

theorem sample_lower (a : Channel)
    (hh : val (scale * scale * scale / (scale * scale - p * T)) ≤ h)
    (hd : val F ≤ d) : val (a.read (sample false p T F)) ≤ a.eval h d := by
  rw [sample_chain]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply a.chain_lower _ hd
  rw [div_eq]
  exact hh

theorem sample_upper (a : Channel)
    (hh : h ≤ val (up (scale * scale * scale) (scale * scale - p * T)))
    (hd : d ≤ val F) (hh₀ : 0 ≤ h) (hd₀ : 0 ≤ d) :
    a.eval h d ≤ val (a.read (sample true p T F)) := by
  rw [sample_chain]
  simp only [↓reduceIte]
  exact a.chain_upper hh hd hh₀ hd₀

end Channel

end ProphetSeparation.Calibration.Grid
