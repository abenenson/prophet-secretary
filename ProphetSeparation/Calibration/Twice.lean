module

public import ProphetSeparation.Calibration.TimeAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second derivatives for price interpolation

Package the two derivatives together with differentiability near
the point. This permits quotient differentiation without assuming
a derivative formula at the breakpoints of the speed polygon.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Filter
open scoped Topology

/-- First and second derivatives, with differentiability in a neighborhood. -/
structure Twice (f : ℝ → ℝ) (v a x : ℝ) : Prop where
  first : HasDerivAt f v x
  nearby : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y
  second : HasDerivAt (deriv f) a x

variable {f g : ℝ → ℝ} {v w a b x : ℝ}

namespace Twice

theorem of_formula (h : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y)
    (hv : g x = v) (ha : HasDerivAt g a x) : Twice f v a x := by
  refine ⟨h.self_of_nhds.congr_deriv hv, h.mono fun y hy ↦ hy.differentiableAt, ?_⟩
  apply ha.congr_of_eventuallyEq
  filter_upwards [h] with _ hy using hy.deriv

theorem congr (h : Twice f v a x) (hv : v = w) (ha : a = b) : Twice f w b x := by
  rwa [← hv, ← ha]

theorem const (r x : ℝ) : Twice (fun _ ↦ r) 0 0 x :=
  of_formula (g := fun _ ↦ 0) (Eventually.of_forall fun _ ↦ hasDerivAt_const _ r)
    rfl (hasDerivAt_const x 0)

theorem id (x : ℝ) : Twice (fun y ↦ y) 1 0 x :=
  of_formula (g := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ hasDerivAt_id' _)
    rfl (hasDerivAt_const x 1)

theorem add (hf : Twice f v a x) (hg : Twice g w b x) :
    Twice (fun y ↦ f y + g y) (v+w) (a+b) x := by
  refine of_formula (g := fun y ↦ deriv f y + deriv g y) ?_ ?_ (hf.second.fun_add hg.second)
  · filter_upwards [hf.nearby, hg.nearby] with y hy hz using hy.hasDerivAt.fun_add hz.hasDerivAt
  rw [hf.first.deriv, hg.first.deriv]

theorem sub (hf : Twice f v a x) (hg : Twice g w b x) :
    Twice (fun y ↦ f y - g y) (v-w) (a-b) x := by
  refine of_formula (g := fun y ↦ deriv f y - deriv g y) ?_ ?_ (hf.second.fun_sub hg.second)
  · filter_upwards [hf.nearby, hg.nearby] with y hy hz using hy.hasDerivAt.fun_sub hz.hasDerivAt
  rw [hf.first.deriv, hg.first.deriv]

theorem mul (hf : Twice f v a x) (hg : Twice g w b x) :
    Twice (fun y ↦ f y * g y) (v * g x + f x * w) (a * g x + 2 * v * w + f x * b) x := by
  refine of_formula (g := fun y ↦ deriv f y * g y + f y * deriv g y) ?_ ?_ ?_
  · filter_upwards [hf.nearby, hg.nearby] with y hy hz using hy.hasDerivAt.mul hz.hasDerivAt
  · rw [hf.first.deriv, hg.first.deriv]
  convert (hf.second.mul hg.first).fun_add (hf.first.mul hg.second) using 1
  rw [hf.first.deriv, hg.first.deriv]
  ring

theorem quotient_first (hf : HasDerivAt f v x) (hg : HasDerivAt g w x) (h : g x ≠ 0) :
    HasDerivAt (fun y ↦ f y / g y) ((v - f x / g x * w) / g x) x := by
  refine (hf.fun_div hg h).congr_deriv ?_
  field_simp

theorem div (hf : Twice f v a x) (hg : Twice g w b x) (h : g x ≠ 0) :
    Twice (fun y ↦ f y / g y) ((v - f x / g x * w) / g x)
      ((a - 2 * w * ((v - f x / g x * w) / g x) - f x / g x * b) / g x) x := by
  let D := fun y ↦ (deriv f y - f y / g y * deriv g y) / g y
  refine of_formula (g := D) ?_ ?_ ?_
  · filter_upwards [hf.nearby, hg.nearby, hg.first.continuousAt.eventually_ne h]
      with y hy hz he using quotient_first hy.hasDerivAt hz.hasDerivAt he
  · unfold D
    rw [hf.first.deriv, hg.first.deriv]
  have hu := quotient_first hf.first hg.first h
  have hd := quotient_first (hf.second.fun_sub (hu.mul hg.second)) hg.first h
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, hf.first.deriv, hg.first.deriv]
  ring

theorem recip (hf : Twice f v a x) (h : f x ≠ 0) :
    Twice (fun y ↦ 1 / f y) (-(v / (f x * f x)))
      ((2 * v * v / f x - a) / (f x * f x)) x := by
  apply ((const 1 x).div hf h).congr <;> field_simp <;> ring

end Twice

end ProphetSeparation.Calibration
