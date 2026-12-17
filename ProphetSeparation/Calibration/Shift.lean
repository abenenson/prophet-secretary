module

public import ProphetSeparation.Calibration.Slice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual and nominal crossings at a common score

The nominal clock runs faster, so its crossing occurs earlier.
Use B for the deficit integrated backwards from this crossing,
and ρ for the elapsed survival change on the extra interval.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

/-- The single deficit budget for the 0.720 mesh. -/
def budget : ℝ := 22158113379 / 10 ^ 12

/-- Deficit density, nominal minus actual. -/
def deficit (s t : Slice) (z : ℝ) := s.D.flow z - t.D.flow z

/-- Prior-weighted deficit from x through the nominal crossing. -/
def B (s t : Slice) (x : ℝ) := s.p * s.tail (s.deficit t) x

/-- Length of the extra interval. -/
def eta (s t : Slice) := t.L - s.L

/-- Actual survival change across the extra interval. -/
def rho (s t : Slice) := s.p * (t.D.T t.L - t.D.T s.L)

/-- Denominator perturbation. -/
def Y (s t : Slice) (x : ℝ) := s.B t x - s.rho t

/-- Comparison data, with s nominal and t actual. -/
structure Shift (s t : Slice) : Prop where
  nom : s.Valid
  act : t.Valid
  prob : t.p = s.p
  score : t.w = s.w
  lower : ∀ z ∈ Icc (0 : ℝ) 1, 720 / 1000 ≤ t.D.G z
  drift : ∀ z ∈ Icc (0 : ℝ) 1, t.D.G z ≤ s.D.G z
  total : areaTo (s.deficit t) 1 ≤ budget

variable {s t : Slice} {x y : ℝ}

theorem budget_pos : 0 < budget := by norm_num [budget]

theorem deficit_cont (s t : Slice) : Continuous (s.deficit t) :=
  s.D.flow_cont.sub t.D.flow_cont

theorem B_cont (s t : Slice) : Continuous (s.B t) :=
  continuous_const.mul (s.tail_cont (s.deficit_cont t))

theorem Y_cont (s t : Slice) : Continuous (s.Y t) :=
  (s.B_cont t).sub continuous_const

theorem flow_eq (s : Slice) (hx : 0 ≤ x) : s.D.flow x = s.D.G x := by
  rw [Drift.flow, max_eq_left hx]

theorem lag_eq (s : Slice) (hl : 0 ≤ s.L) (hx : 0 ≤ x) :
    s.lag x = ∫ z in x..s.L, s.D.flow z :=
  s.D.T_sub hx hl

theorem deficit_eq (s t : Slice) (hx : 0 ≤ x) :
    areaTo (s.deficit t) x = s.D.T x - t.D.T x := by
  rw [s.D.T_flow hx, t.D.T_flow hx]
  exact integral_sub (s.D.flow_cont.intervalIntegrable _ _) (t.D.flow_cont.intervalIntegrable _ _)

namespace Shift

variable (H : Shift s t)
include H

theorem deficit_nonneg (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ s.deficit t x := by
  rw [deficit, flow_eq _ hx.1, flow_eq _ hx.1]
  exact sub_nonneg.mpr (H.drift x hx)

theorem deficit_mono : MonotoneOn (areaTo (s.deficit t)) (Icc 0 1) := by
  intro x hx y hy hxy
  apply sub_nonneg.mp
  rw [areaTo_sub (s.deficit_cont t)]
  exact integral_nonneg hxy fun _ hz ↦ H.deficit_nonneg (Icc_subset_Icc hx.1 hy.2 hz)

theorem B_nonneg (hx : x ∈ Icc (0 : ℝ) s.L) : 0 ≤ s.B t x :=
  mul_nonneg H.nom.prob.1 (tail_nonneg (fun _ h ↦ H.deficit_nonneg h) (s.deficit_cont t)
    H.nom.time.2 hx)

theorem B_anti : AntitoneOn (s.B t) (Icc 0 s.L) := by
  intro x hx y hy hxy
  have hm : Icc (0 : ℝ) s.L ⊆ Icc 0 1 := Icc_subset_Icc le_rfl H.nom.time.2
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (H.deficit_mono (hm hx) (hm hy) hxy) _)
    H.nom.prob.1

theorem B_le (hx : x ∈ Icc (0 : ℝ) s.L) : s.B t x ≤ s.p * budget := by
  refine (H.B_anti ⟨le_rfl, H.nom.time.1.le⟩ hx hx.1).trans ?_
  rw [B, tail, areaTo_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left ((H.deficit_mono ⟨H.nom.time.1.le, H.nom.time.2⟩
    ⟨zero_le_one, le_rfl⟩ H.nom.time.2).trans H.total) H.nom.prob.1

theorem Y_eq (hx : 0 ≤ x) :
    s.Y t x = t.D.level t.p t.a x - s.D.level s.p s.a x := by
  rw [Y, B, tail, deficit_eq _ _ H.nom.time.1.le, deficit_eq _ _ hx, rho, level_eq,
    level_eq, lag, lag, H.prob]
  ring

theorem h_difference (hx : 0 ≤ x) :
    s.h x - t.h x = s.h x * t.h x * s.Y t x := by
  have hs := s.D.level_pos H.nom.prob.1 H.nom.pos x
  have ht := t.D.level_pos H.act.prob.1 H.act.pos x
  rw [H.Y_eq hx]
  unfold h
  field_simp

theorem order : s.L ≤ t.L := by
  by_contra! h
  have hr : s.rho t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos H.nom.prob.1
    (sub_nonpos.mpr (t.D.T_mono h.le))
  have hi : t.w ≤ s.D.run s.p s.a t.L := by
    refine integral_mono_on H.act.time.1.le (H.act.h_cont.intervalIntegrable _ _)
      (H.nom.h_cont.intervalIntegrable _ _) ?_
    intro x hx
    change t.h x ≤ s.h x
    apply sub_nonneg.mp
    rw [H.h_difference hx.1]
    exact mul_nonneg (mul_pos (H.nom.h_pos x) (H.act.h_pos x)).le
      (sub_nonneg.mpr (hr.trans (H.B_nonneg ⟨hx.1, hx.2.trans h.le⟩)))
  exact (s.D.run_strict H.nom.prob.1 H.nom.pos h).not_ge (H.score.ge.trans hi)

theorem eta_nonneg : 0 ≤ s.eta t := sub_nonneg.mpr H.order

theorem rho_nonneg : 0 ≤ s.rho t :=
  mul_nonneg H.nom.prob.1 (sub_nonneg.mpr (t.D.T_mono H.order))

theorem c_le : t.c ≤ s.c := by
  rw [c, c, H.prob]
  exact mul_le_mul_of_nonneg_left ((H.drift _ ⟨H.act.time.1.le, H.act.time.2⟩).trans
    (s.D.anti H.nom.time.1.le H.act.time.1.le H.order)) H.nom.prob.1

theorem rho_lower : s.p * (720 / 1000) * s.eta t ≤ s.rho t := by
  have he : (∫ _ in s.L..t.L, (720 / 1000 : ℝ)) ≤ t.D.T t.L - t.D.T s.L := by
    rw [t.D.T_sub H.nom.time.1.le H.act.time.1.le]
    refine integral_mono_on H.order intervalIntegrable_const
      (t.D.flow_cont.intervalIntegrable _ _) ?_
    intro z hz
    have hz' := Icc_subset_Icc H.nom.time.1.le H.act.time.2 hz
    rw [t.flow_eq hz'.1]
    exact H.lower z hz'
  rw [integral_const, smul_eq_mul, mul_comm] at he
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he H.nom.prob.1

theorem rho_le : s.rho t ≤ s.c * s.eta t := by
  have he : t.D.T t.L - t.D.T s.L ≤ ∫ _ in s.L..t.L, s.D.G s.L := by
    rw [t.D.T_sub H.nom.time.1.le H.act.time.1.le]
    refine integral_mono_on H.order (t.D.flow_cont.intervalIntegrable _ _)
      intervalIntegrable_const ?_
    intro z hz
    have hz' := Icc_subset_Icc H.nom.time.1.le H.act.time.2 hz
    rw [t.flow_eq hz'.1]
    exact (H.drift z hz').trans (s.D.anti H.nom.time.1.le hz'.1 hz.1)
  rw [integral_const, smul_eq_mul, mul_comm] at he
  rw [c, mul_assoc]
  exact mul_le_mul_of_nonneg_left he H.nom.prob.1

theorem first_tail :
    (∫ x in (0 : ℝ)..s.L, s.h x - t.h x) = ∫ x in s.L..t.L, t.h x := by
  rw [integral_sub (H.nom.h_cont.intervalIntegrable _ _) (H.act.h_cont.intervalIntegrable _ _),
    ← areaTo_sub H.act.h_cont s.L t.L]
  exact congrArg (· - areaTo t.h s.L) H.score.symm

theorem eta_le_first : s.eta t ≤ ∫ x in s.L..t.L, t.h x := by
  have ht : (∫ _ in s.L..t.L, (1 : ℝ)) ≤ ∫ x in s.L..t.L, t.h x :=
    integral_mono_on H.order intervalIntegrable_const (H.act.h_cont.intervalIntegrable _ _)
      fun _ hx ↦ H.act.one_le hx.2
  simpa [eta] using ht

end Shift

end ProphetSeparation.Calibration.Slice
