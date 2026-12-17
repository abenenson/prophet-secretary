module

public import ProphetSeparation.Calibration.Offsets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The adverse quadratic remainder

Remove the decreasing nonnegative part of the square against
the two signed prefix densities. Only a square no larger than
the terminal perturbation squared remains.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

/-- Decreasing part removed by the two prefix tests. -/
def dropPart (s t : Slice) (x : ℝ) := s.B t x * max (s.B t x - 2 * s.rho t) 0

/-- Coefficient of the square in the signed expansion. -/
def adverse (s t : Slice) (C : ℝ → ℝ) (u e x : ℝ) :=
  -(t.h x * s.tilted C u e x + t.h x ^ 2 * s.weighted C u x)

/-- Pointwise majorant after factoring out the cubic moment. -/
def allowance (f h u E : ℝ) := f * (E + (2 + f) * h * u)

variable {s t : Slice} {x y : ℝ}

variable {C : ℝ → ℝ} {u e : ℝ}

theorem drop_cont (s t : Slice) : Continuous (s.dropPart t) :=
  (s.B_cont t).mul (((s.B_cont t).sub continuous_const).max continuous_const)

namespace Shift

variable (H : Shift s t)
include H

theorem drop_nonneg (hx : x ∈ Icc (0 : ℝ) s.L) : 0 ≤ s.dropPart t x :=
  mul_nonneg (H.B_nonneg hx) (le_max_right _ _)

theorem drop_anti : AntitoneOn (s.dropPart t) (Icc 0 s.L) := by
  intro x hx y hy hxy
  have h := H.B_anti hx hy hxy
  exact mul_le_mul h (max_le_max (sub_le_sub h le_rfl) le_rfl)
    (le_max_right _ _) (H.B_nonneg hx)

theorem remain (hx : x ∈ Icc (0 : ℝ) s.L) :
    s.Y t x ^ 2 - s.dropPart t x ∈ Icc 0 (s.rho t ^ 2) := by
  unfold Y dropPart
  rcases le_total (s.B t x - 2 * s.rho t) 0 with h | h
  · rw [max_eq_right h, mul_zero, sub_zero]
    exact ⟨sq_nonneg _, by linarith only [mul_nonpos_of_nonneg_of_nonpos (H.B_nonneg hx) h]⟩
  rw [max_eq_left h, show (s.B t x - s.rho t) ^ 2 - s.B t x * (s.B t x - 2 * s.rho t)
    = s.rho t ^ 2 by ring]
  exact ⟨sq_nonneg _, le_rfl⟩

theorem adverse_cont (h : s.Offsets C u e) : Continuous (s.adverse t C u e) :=
  ((H.act.h_cont.mul (H.nom.tilt_cont h.cont u e)).add
    ((H.act.h_cont.pow 2).mul (H.nom.weight_cont h.cont u))).neg

theorem drop_cost (h : s.Offsets C u e) :
    (∫ x in (0 : ℝ)..s.L, s.dropPart t x * s.adverse t C u e x) ≤ 0 := by
  have hL : s.L ∈ Icc (0 : ℝ) s.L := ⟨H.nom.time.1.le, le_rfl⟩
  have ha : AntitoneOn (fun z ↦ s.dropPart t z * t.h z) (Icc 0 s.L) :=
    fun _ hx _ hy hxy ↦ mul_le_mul (H.drop_anti hx hy hxy) (H.act.h_anti hxy)
      (H.act.h_pos _).le (H.drop_nonneg hx)
  have hb : AntitoneOn (fun z ↦ s.dropPart t z * t.h z ^ 2) (Icc 0 s.L) :=
    fun _ hx y hy hxy ↦ mul_le_mul (H.drop_anti hx hy hxy)
      (pow_le_pow_left₀ (H.act.h_pos y).le (H.act.h_anti hxy) 2) (sq_nonneg _) (H.drop_nonneg hx)
  have h₁ := prefix_weight (f := fun z ↦ s.dropPart t z * t.h z) H.nom.time.1.le
    (mul_nonneg (H.drop_nonneg hL) (H.act.h_pos _).le) ha (H.nom.tilt_cont h.cont u e)
    (fun _ hx ↦ h.tilt_prefix hx)
  have h₂ := prefix_weight (f := fun z ↦ s.dropPart t z * t.h z ^ 2) H.nom.time.1.le
    (mul_nonneg (H.drop_nonneg hL) (sq_nonneg _)) hb (H.nom.weight_cont h.cont u)
    (fun _ hx ↦ h.weight_prefix hx)
  have hf : Continuous (fun z ↦ s.dropPart t z * t.h z * s.tilted C u e z) :=
    ((s.drop_cont t).mul H.act.h_cont).mul (H.nom.tilt_cont h.cont u e)
  have hg : Continuous (fun z ↦ s.dropPart t z * t.h z ^ 2 * s.weighted C u z) :=
    ((s.drop_cont t).mul (H.act.h_cont.pow 2)).mul (H.nom.weight_cont h.cont u)
  have he := neg_nonpos.mpr (add_nonneg h₁ h₂)
  rw [← integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← integral_neg] at he
  refine le_trans (le_of_eq (integral_congr ?_)) he
  intro z _
  dsimp only [adverse]
  ring

variable {f b E : ℝ}

theorem adverse_le (h : s.Offsets C u e) (hf : 0 ≤ f) (hb : s.h 0 ≤ b)
    (hE : max e 0 ≤ E) (hx : x ∈ Icc (0 : ℝ) s.L) (ht : t.h x ≤ f * s.h x) :
    s.adverse t C u e x ≤ allowance f b u E * s.h x ^ 3 := by
  have hs := H.nom.h_pos x
  have hp := H.act.h_pos x
  have hu := h.credit
  have hl := (H.nom.h_anti hx.1).trans hb
  have he := (le_max_right e 0).trans hE
  have hd : 0 ≤ s.tail C x := tail_nonneg h.nonneg h.cont H.nom.time.2 hx
  have h₁ : 2 * s.h x + t.h x ≤ (2 + f) * b := by
    rw [add_mul]
    exact add_le_add (by gcongr) (ht.trans (mul_le_mul_of_nonneg_left hl hf))
  calc
    _ = t.h x * s.h x ^ 2 * (e + (2 * s.h x + t.h x) * (u - s.tail C x)) := by
      unfold adverse tilted weighted net
      ring
    _ ≤ t.h x * s.h x ^ 2 * (E + (2 * s.h x + t.h x) * u) := by
      have he' := (le_max_left e 0).trans hE
      gcongr
      exact sub_le_self _ hd
    _ ≤ f * s.h x * s.h x ^ 2 * (E + (2 + f) * b * u) := by
      have := hs.trans_le hl
      gcongr
    _ = _ := by unfold allowance; ring

theorem square_cost (h : s.Offsets C u e) (hf : 0 ≤ f) (hb : s.h 0 ≤ b)
    (hE : max e 0 ≤ E) (ht : ∀ x ∈ Icc (0 : ℝ) s.L, t.h x ≤ f * s.h x) :
    (∫ z in (0 : ℝ)..s.L, s.Y t z ^ 2 * s.adverse t C u e z) ≤
      s.rho t ^ 2 * (s.K * allowance f b u E) := by
  have hc : Continuous (fun z ↦ s.Y t z ^ 2 * s.adverse t C u e z) :=
    ((s.Y_cont t).pow 2).mul (H.adverse_cont h)
  have hd : Continuous (fun z ↦ s.dropPart t z * s.adverse t C u e z) :=
    (s.drop_cont t).mul (H.adverse_cont h)
  have ha : 0 ≤ allowance f b u E := by
    have := (H.nom.h_pos _).trans_le hb
    have := h.credit
    have := (le_max_right e 0).trans hE
    unfold allowance
    positivity
  have hq : Continuous (fun z ↦ s.rho t ^ 2 * allowance f b u E * s.h z ^ 3) :=
    continuous_const.mul (H.nom.h_cont.pow 3)
  have he : (∫ z in (0 : ℝ)..s.L, s.Y t z ^ 2 * s.adverse t C u e z -
      s.dropPart t z * s.adverse t C u e z) ≤
        ∫ z in (0 : ℝ)..s.L, s.rho t ^ 2 * allowance f b u E * s.h z ^ 3 := by
    refine integral_mono_on H.nom.time.1.le ((hc.sub hd).intervalIntegrable _ _)
      (hq.intervalIntegrable _ _) ?_
    intro z hz
    rw [← sub_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.adverse_le h hf hb hE hz (ht z hz)) (H.remain hz).1
      |>.trans (mul_le_mul_of_nonneg_right (H.remain hz).2 (mul_nonneg ha
        (pow_nonneg (H.nom.h_pos _).le 3)))
  rw [integral_sub (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    integral_const_mul] at he
  unfold K areaTo
  linarith only [he, H.drop_cost h]

end Shift

end ProphetSeparation.Calibration.Slice
