module

public import ProphetSeparation.Calibration.Deviation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix inequalities for the signed price correction

Subtract a constant u from the remaining price integral and center
the cubic coefficient by e. The two signed densities have nonnegative
integrals on every initial interval, even when e is negative.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

/-- Remaining price after the constant deduction. -/
def net (s : Slice) (C : ℝ → ℝ) (u x : ℝ) := s.tail C x - u

/-- Signed quadratic density. -/
def weighted (s : Slice) (C : ℝ → ℝ) (u x : ℝ) := s.h x ^ 2 * s.net C u x

/-- Signed cubic density. -/
def tilted (s : Slice) (C : ℝ → ℝ) (u e x : ℝ) :=
  2 * s.h x * s.weighted C u x - e * s.h x ^ 2

/-- Offsets satisfying the two integral sign tests. -/
structure Offsets (s : Slice) (C : ℝ → ℝ) (u e : ℝ) : Prop where
  valid : s.Valid
  cont : Continuous C
  nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ C x
  credit : 0 ≤ u
  cap : u ≤ s.c * s.M C / (1 + s.c * s.J)
  center : e * s.J ≤ 2 * (s.N C - u * s.K)

variable {s : Slice} {C : ℝ → ℝ} {u e x : ℝ}

theorem Valid.weight_cont (H : s.Valid) (hc : Continuous C) (u : ℝ) :
    Continuous (s.weighted C u) :=
  (H.h_cont.pow 2).mul ((s.tail_cont hc).sub continuous_const)

theorem Valid.tilt_cont (H : s.Valid) (hc : Continuous C) (u e : ℝ) :
    Continuous (s.tilted C u e) :=
  ((continuous_const.mul H.h_cont).mul (H.weight_cont hc u)).sub
    (continuous_const.mul (H.h_cont.pow 2))

theorem Valid.weight_area (H : s.Valid) (hc : Continuous C) (u : ℝ) :
    (∫ z in (0 : ℝ)..s.L, s.weighted C u z) = s.M C - u * s.J := by
  have ht : Continuous (fun z ↦ s.h z ^ 2 * s.tail C z) := (H.h_cont.pow 2).mul (s.tail_cont hc)
  have hq : Continuous (fun z ↦ s.h z ^ 2) := H.h_cont.pow 2
  unfold M J areaTo
  rw [← integral_const_mul, ← integral_sub (ht.intervalIntegrable _ _)
    ((hq.intervalIntegrable _ _).const_mul _)]
  apply integral_congr
  intro z _
  simp only [weighted, net]
  ring

theorem Valid.cubic_area (H : s.Valid) (hc : Continuous C) (u : ℝ) :
    (∫ z in (0 : ℝ)..s.L, s.h z * s.weighted C u z) = s.N C - u * s.K := by
  have ht : Continuous (fun z ↦ s.h z ^ 3 * s.tail C z) := (H.h_cont.pow 3).mul (s.tail_cont hc)
  have hq : Continuous (fun z ↦ s.h z ^ 3) := H.h_cont.pow 3
  unfold N K areaTo
  rw [← integral_const_mul, ← integral_sub (ht.intervalIntegrable _ _)
    ((hq.intervalIntegrable _ _).const_mul _)]
  apply integral_congr
  intro z _
  simp only [weighted, net]
  ring

theorem Valid.tilt_area (H : s.Valid) (hc : Continuous C) (u e x : ℝ) :
    (∫ z in (0 : ℝ)..x, s.tilted C u e z) =
      2 * (∫ z in (0 : ℝ)..x, s.h z * s.weighted C u z) -
        e * (∫ z in (0 : ℝ)..x, s.h z ^ 2) := by
  have ht : Continuous (fun z ↦ s.h z * s.weighted C u z) := H.h_cont.mul (H.weight_cont hc u)
  have hq : Continuous (fun z ↦ s.h z ^ 2) := H.h_cont.pow 2
  rw [← integral_const_mul, ← integral_const_mul e,
    ← integral_sub ((ht.intervalIntegrable _ _).const_mul 2) ((hq.intervalIntegrable _ _).const_mul e)]
  apply integral_congr
  intro z _
  simp only [tilted, mul_assoc]

namespace Offsets

variable (H : Offsets s C u e)
include H

theorem offset_le : u * s.J ≤ s.M C := by
  have hj := H.valid.J_pos
  have hm := H.valid.M_nonneg H.cont H.nonneg
  have hc := H.valid.c_nonneg
  refine (mul_le_mul_of_nonneg_right H.cap hj.le).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hm]

theorem net_anti : AntitoneOn (s.net C u) (Icc 0 s.L) := by
  intro x hx y hy hxy
  have he : areaTo C x ≤ areaTo C y := by
    apply sub_nonneg.mp
    rw [areaTo_sub H.cont]
    exact integral_nonneg hxy fun _ hz ↦ H.nonneg _ (Icc_subset_Icc hx.1
      (hy.2.trans H.valid.time.2) hz)
  exact sub_le_sub (sub_le_sub_left he _) le_rfl

theorem weight_prefix (hx : x ∈ Icc (0 : ℝ) s.L) :
    0 ≤ ∫ z in (0 : ℝ)..x, s.weighted C u z := by
  refine Shift.positive_first (H.valid.weight_cont H.cont u) ?_ ?_ hx
  · rw [H.valid.weight_area H.cont]
    exact sub_nonneg.mpr H.offset_le
  intro y z hy hyz hz h
  have he := neg_of_mul_neg_right h (sq_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    ((H.net_anti ⟨hy, hyz.trans hz⟩ ⟨hy.trans hyz, hz⟩ hyz).trans he.le)

theorem cubic_prefix (hx : x ∈ Icc (0 : ℝ) s.L) :
    0 ≤ ∫ z in (0 : ℝ)..x, s.h z * s.weighted C u z :=
  prefix_weight hx.1 (H.valid.h_pos x).le (H.valid.h_anti.antitoneOn _)
    (H.valid.weight_cont H.cont u) (fun _ hz ↦ H.weight_prefix ⟨hz.1, hz.2.trans hx.2⟩)

theorem cubic_nonneg : 0 ≤ s.N C - u * s.K := by
  rw [← H.valid.cubic_area H.cont]
  exact H.cubic_prefix ⟨H.valid.time.1.le, le_rfl⟩

theorem tilt_prefix (hx : x ∈ Icc (0 : ℝ) s.L) :
    0 ≤ ∫ z in (0 : ℝ)..x, s.tilted C u e z := by
  rcases le_total e 0 with he | he
  · rw [H.valid.tilt_area H.cont]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg he
      (integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _)).trans
      (mul_nonneg (by norm_num) (H.cubic_prefix hx)))
  refine Shift.positive_first (H.valid.tilt_cont H.cont u e) ?_ ?_ hx
  · rw [H.valid.tilt_area H.cont, H.valid.cubic_area H.cont]
    exact sub_nonneg.mpr H.center
  have heq (z : ℝ) :
      s.tilted C u e z = s.h z ^ 2 * (2 * s.h z * s.net C u z - e) := by
    unfold tilted weighted
    ring
  intro y z hy hyz hz ht
  rw [heq] at ht ⊢
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  apply sub_nonpos.mpr
  rcases le_total (s.net C u z) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by have := H.valid.h_pos z; positivity) h).trans he
  have hn := H.net_anti ⟨hy, hyz.trans hz⟩ ⟨hy.trans hyz, hz⟩ hyz
  have hh := mul_le_mul_of_nonneg_left (H.valid.h_anti hyz) (by norm_num : (0 : ℝ) ≤ 2)
  exact (mul_le_mul hh hn h (by have := H.valid.h_pos y; positivity)).trans
    (sub_neg.mp (neg_of_mul_neg_right ht (sq_nonneg _))).le

end Offsets

end ProphetSeparation.Calibration.Slice
