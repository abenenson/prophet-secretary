module

public import ProphetSeparation.Calibration.Twice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A separate interpolation penalty for each axis

Adding a quadratic with constant second derivative makes the
restriction convex. Only the open interval requires derivatives.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Interpolation

/-- A second derivative lower bound on the open interval. -/
structure Curvature (f : ℝ → ℝ) (l r d : ℝ) : Prop where
  cont : ContinuousOn f (Icc l r)
  pos : 0 ≤ d
  second : ∀ x ∈ Ioo l r, ∃ v a, Twice f v a x ∧ -d ≤ a

variable {l r d a b : ℝ} {f : ℝ → ℝ}

theorem penalty (x d : ℝ) : Twice (fun z ↦ d / 2 * z ^ 2) (d * x) d x := by
  simp only [sq]
  apply ((Twice.const (d / 2) x).mul ((Twice.id x).mul (Twice.id x))).congr <;> ring

theorem Curvature.chord (h : Curvature f l r d) :
    Chord (fun z ↦ f z + d / 2 * z ^ 2) l r := by
  have ha (x : ℝ) (hx : x ∈ Ioo l r) :
      ∃ v a, Twice (fun z ↦ f z + d / 2 * z ^ 2) v a x ∧ 0 ≤ a := by
    obtain ⟨v, a, hv, hd⟩ := h.second x hx
    exact ⟨_, _, hv.add (penalty x d), by linarith⟩
  apply Slice.chord_of_convex
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    (h.cont.add (continuousOn_const.mul (continuousOn_id.pow 2)))
  · rw [interior_Icc]
    intro x hx
    obtain ⟨_, _, hv, _⟩ := ha x hx
    exact hv.first.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨_, _, hv, _⟩ := ha x hx
    exact hv.second.differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  obtain ⟨_, _, hv, hd⟩ := ha x hx
  exact hd.trans_eq hv.second.deriv.symm

theorem Curvature.bound (h : Curvature f l r d) (hl : f l ≤ b) (hr : f r ≤ b)
    (hx : a ∈ Icc l r) : f a ≤ b + d * (r-l)^2 / 8 := by
  rcases (hx.1.trans hx.2).eq_or_lt with he | he
  · subst r
    have : a = l := le_antisymm hx.2 hx.1
    simpa [this] using hl
  obtain ⟨p, hp, hm⟩ := mix_of_point he hx
  have ht := h.chord l (left_mem_Icc.mpr he.le) r (right_mem_Icc.mpr he.le) p hp
  rw [← hm] at ht
  have hs := mix_mono hp hl hr
  have hd := mul_nonneg h.pos (sq_nonneg ((2*p-1)*(r-l)))
  rw [hm] at ht ⊢
  unfold mix at *
  linarith only [hs, ht, hd]

end ProphetSeparation.Calibration
