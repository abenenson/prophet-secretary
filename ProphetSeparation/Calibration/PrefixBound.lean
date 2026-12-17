module

public import ProphetSeparation.Calibration.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix dominance of the first two reciprocal moments

The difference of the first powers has its positive part first.
Against the decreasing sum of the reciprocals the resulting prefix
inequality also controls the second powers, including the extra tail.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice.Shift

open Set

open intervalIntegral

variable {s t : Slice} {x y : ℝ}

variable (H : Shift s t)
include H

omit H in
theorem positive_first {f : ℝ → ℝ} {L : ℝ} (hc : Continuous f)
    (ht : 0 ≤ ∫ z in (0 : ℝ)..L, f z)
    (hne : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → f u < 0 → f v ≤ 0)
    (hx : x ∈ Icc (0 : ℝ) L) : 0 ≤ ∫ z in (0 : ℝ)..x, f z := by
  by_cases h : ∀ z ∈ Icc (0 : ℝ) x, 0 ≤ f z
  · exact integral_nonneg hx.1 h
  push Not at h
  obtain ⟨u, hu, hf⟩ := h
  have h₀ : (∫ z in x..L, f z) ≤ 0 := by
    have he := integral_nonneg (μ := MeasureTheory.volume) (f := fun z ↦ -f z) hx.2
      (fun _ hz ↦ neg_nonneg.mpr (hne u _ hu.1 (hu.2.trans hz.1) hz.2 hf))
    rwa [integral_neg, neg_nonneg] at he
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x L)] at ht
  linarith only [h₀, ht]

theorem Y_anti : AntitoneOn (s.Y t) (Icc 0 s.L) :=
  fun _ hx _ hy h ↦ sub_le_sub (H.B_anti hx hy h) le_rfl

theorem first_prefix (hx : x ∈ Icc (0 : ℝ) s.L) :
    0 ≤ ∫ z in (0 : ℝ)..x, s.h z - t.h z := by
  apply positive_first (f := fun z ↦ s.h z - t.h z) (H.nom.h_cont.sub H.act.h_cont)
    (H.first_tail.symm ▸ (H.eta_nonneg.trans H.eta_le_first)) _ hx
  intro u v hu huv hv h
  rw [H.h_difference hu] at h
  rw [H.h_difference (hu.trans huv)]
  have he := neg_of_mul_neg_right h (mul_pos (H.nom.h_pos _) (H.act.h_pos _)).le
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (H.nom.h_pos _) (H.act.h_pos _)).le
    ((H.Y_anti ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩ huv).trans he.le)

theorem second_comparison (hx : x ∈ Icc (0 : ℝ) s.L) {b : ℝ} (hb : b ≤ s.h x + t.h x) :
    b * (∫ z in (0 : ℝ)..x, s.h z - t.h z) ≤
      (∫ z in (0 : ℝ)..x, s.h z ^ 2) - ∫ z in (0 : ℝ)..x, t.h z ^ 2 := by
  have ha : AntitoneOn (fun z ↦ s.h z + t.h z - b) (Icc 0 x) :=
    fun _ _ _ _ h ↦ sub_le_sub (add_le_add (H.nom.h_anti h) (H.act.h_anti h)) le_rfl
  have he := prefix_weight (f := fun z ↦ s.h z + t.h z - b)
    (g := fun z ↦ s.h z - t.h z) hx.1 (sub_nonneg.mpr hb)
    ha (H.nom.h_cont.sub H.act.h_cont) (fun _ hz ↦ H.first_prefix ⟨hz.1, hz.2.trans hx.2⟩)
  rw [← integral_const_mul, ← integral_sub (f := fun z ↦ s.h z ^ 2) (g := fun z ↦ t.h z ^ 2)
    ((H.nom.h_cont.pow 2).intervalIntegrable _ _) ((H.act.h_cont.pow 2).intervalIntegrable _ _)]
  apply sub_nonneg.mp
  rw [← integral_sub (f := fun z ↦ s.h z ^ 2 - t.h z ^ 2)
    (g := fun z ↦ b * (s.h z - t.h z))
    (((H.nom.h_cont.pow 2).sub (H.act.h_cont.pow 2)).intervalIntegrable _ _)
    (((H.nom.h_cont.sub H.act.h_cont).intervalIntegrable _ _).const_mul _)]
  refine he.trans_eq (integral_congr ?_)
  intro z _
  dsimp only
  ring

theorem second_prefix (hx : x ∈ Icc (0 : ℝ) s.L) :
    (∫ z in (0 : ℝ)..x, t.h z ^ 2) ≤ ∫ z in (0 : ℝ)..x, s.h z ^ 2 := by
  have h := H.second_comparison hx (add_nonneg (H.nom.h_pos _).le (H.act.h_pos _).le)
  rwa [zero_mul, sub_nonneg] at h

theorem J_le : t.J ≤ s.J := by
  have h := H.second_comparison ⟨H.nom.time.1.le, le_rfl⟩
    (le_add_of_nonneg_left (H.nom.h_pos s.L).le : t.h s.L ≤ s.h s.L + t.h s.L)
  rw [H.first_tail, ← integral_const_mul] at h
  have ht : (∫ z in s.L..t.L, t.h z ^ 2) ≤ ∫ z in s.L..t.L, t.h s.L * t.h z := by
    refine integral_mono_on H.order ((H.act.h_cont.pow 2).intervalIntegrable _ _)
      ((H.act.h_cont.intervalIntegrable _ _).const_mul _) ?_
    intro z hz
    rw [sq]
    exact mul_le_mul_of_nonneg_right (H.act.h_anti hz.1) (H.act.h_pos z).le
  have he := integral_add_adjacent_intervals (a := 0) (b := s.L) (c := t.L)
    (f := fun x ↦ t.h x ^ 2) (μ := MeasureTheory.volume)
    ((H.act.h_cont.pow 2).intervalIntegrable _ _) ((H.act.h_cont.pow 2).intervalIntegrable _ _)
  unfold J areaTo
  linarith only [he, h, ht]

theorem first_identity (hx : 0 ≤ x) :
    s.h x - t.h x = s.h x ^ 2 * s.Y t x - s.h x ^ 2 * t.h x * s.Y t x ^ 2 := by
  linarith only [H.h_difference hx,
    congrArg (fun z ↦ s.h x * s.Y t x * z) (H.h_difference hx)]

theorem second_identity (hx : 0 ≤ x) :
    s.h x ^ 2 - t.h x ^ 2 =
      2 * s.h x ^ 3 * s.Y t x - s.h x ^ 2 * t.h x * (2 * s.h x + t.h x) * s.Y t x ^ 2 := by
  have h := H.h_difference hx
  linarith only [congrArg (fun z ↦
    (s.h x + t.h x - s.h x * (2 * s.h x + t.h x) * s.Y t x) * z) h]

theorem eta_rho : s.eta t + s.rho t * s.J ≤ s.p * budget * s.J := by
  have hs : (∫ z in (0 : ℝ)..s.L, s.h z - t.h z) ≤
      ∫ z in (0 : ℝ)..s.L, (s.p * budget - s.rho t) * s.h z ^ 2 := by
    refine integral_mono_on H.nom.time.1.le
      ((H.nom.h_cont.sub H.act.h_cont).intervalIntegrable _ _)
      (((H.nom.h_cont.pow 2).intervalIntegrable _ _).const_mul _) ?_
    intro z hz
    have ht := H.act.h_pos z
    rw [H.first_identity hz.1, mul_comm (s.p * budget - s.rho t)]
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (H.B_le hz) le_rfl) (sq_nonneg _))
  rw [H.first_tail, integral_const_mul] at hs
  unfold J areaTo
  linarith only [hs, H.eta_le_first]

theorem rho_budget : s.rho t ≤ s.p * budget :=
  le_of_mul_le_mul_right ((le_add_of_nonneg_left H.eta_nonneg).trans H.eta_rho) H.nom.J_pos

theorem eta_bound {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ s.p * (720 / 1000)) :
    s.eta t ≤ s.p * budget * s.J / (1 + d * s.J) := by
  have hj := H.nom.J_pos
  rw [le_div_iff₀ (by positivity)]
  have h := (mul_le_mul_of_nonneg_right hu H.eta_nonneg).trans H.rho_lower
  linarith only [H.eta_rho, mul_le_mul_of_nonneg_right h hj.le]

end ProphetSeparation.Calibration.Slice.Shift
