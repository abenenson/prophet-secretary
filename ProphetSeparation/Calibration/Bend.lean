module

public import ProphetSeparation.Calibration.Fixed
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex quadrature integrands at a valid crossing

The two factors have nondecreasing derivatives. Their nonnegative
powers and products remain convex because both factors decrease.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

open Grid Interpolation

variable {s : Slice} {x y : ℝ}

theorem chord_of_convex {f : ℝ → ℝ} {a b : ℝ} (h : ConvexOn ℝ (Icc a b) f) :
    Chord f a b := by
  intro x hx y hy p hp
  exact h.2 hx hy (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel _ _)

theorem cost_tail_anti (s : Slice) : Antitone (s.tail costCurve) := by
  intro x y hxy
  refine sub_le_sub_left (sub_nonneg.mp ?_) _
  rw [areaTo_sub cost_cont]
  exact integral_nonneg hxy fun _ _ ↦ cost_nonneg _

theorem cost_tail_pos (hx : x ≤ s.L) : 0 ≤ s.tail costCurve x := by
  rw [tail, areaTo_sub cost_cont]
  exact integral_nonneg hx fun _ _ ↦ cost_nonneg _

theorem cost_tail_convex (s : Slice) :
    ConvexOn ℝ (Icc 0 s.L) (s.tail costCurve) := by
  have hd (z : ℝ) : HasDerivAt (s.tail costCurve) (-costCurve z) z := by
    simpa using! (areaTo_deriv cost_cont z).const_sub (areaTo costCurve s.L)
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (s.tail_cont cost_cont).continuousOn
    fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt
  intro x _ y _ hxy
  rw [(hd x).deriv, (hd y).deriv]
  exact neg_le_neg (cost_anti hxy)

namespace Valid

variable (H : s.Valid)
include H

theorem h_deriv (hx : 0 < x) :
    HasDerivAt s.h (-(s.p * s.D.G x * s.h x ^ 2)) x := by
  have hd : HasDerivAt (s.D.level s.p s.a) (s.p * s.D.G x) x :=
    ((s.D.T_deriv hx).const_mul s.p).const_add s.a
  convert hd.inv (s.D.level_pos H.prob.1 H.pos x).ne' using 1
  · rfl
  unfold h
  rw [inv_pow]
  ring

theorem h_convex : ConvexOn ℝ (Icc 0 s.L) s.h := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) H.h_cont.continuousOn
  · rw [interior_Icc]
    exact fun _ hz ↦ (H.h_deriv hz.1).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(H.h_deriv hx.1).deriv, (H.h_deriv hy.1).deriv]
  exact neg_le_neg (mul_le_mul
    (mul_le_mul_of_nonneg_left (s.D.anti hx.1.le hy.1.le hxy) H.prob.1)
    (pow_le_pow_left₀ (H.h_pos y).le (H.h_anti hxy) 2) (sq_nonneg _)
    (mul_nonneg H.prob.1 (s.D.bounds x hx.1.le).1))

theorem power_chord (n : ℕ) : Chord (fun z ↦ s.h z ^ n) 0 s.L :=
  chord_of_convex (H.h_convex.pow (fun _ _ ↦ (H.h_pos _).le) n)

theorem cost_chord (n : ℕ) :
    Chord (fun z ↦ s.h z ^ n * s.tail costCurve z) 0 s.L := by
  have ha : AntitoneOn (s.h ^ n) (Icc 0 s.L) :=
    fun _ _ y _ h ↦ pow_le_pow_left₀ (H.h_pos y).le (H.h_anti h) n
  exact chord_of_convex ((H.h_convex.pow (fun _ _ ↦ (H.h_pos _).le) n).mul
    s.cost_tail_convex (fun _ _ ↦ pow_nonneg (H.h_pos _).le n)
    (fun _ hz ↦ cost_tail_pos hz.2) (ha.monovaryOn (s.cost_tail_anti.antitoneOn _)))

end Valid

end ProphetSeparation.Calibration.Slice
