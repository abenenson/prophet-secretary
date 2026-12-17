module

public import ProphetSeparation.Calibration.PrefixBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bounds for the actual second moment

Compare squared deviations from one on the common interval,
retaining the length correction. A separate variance inequality
gives the bound from the score divided by the crossing length.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice.Shift

open Set

open intervalIntegral

variable {s t : Slice} {x y : ℝ}

variable (H : Shift s t)
include H

omit H in
theorem deviation (hs : s.Valid) (b : ℝ) :
    (∫ z in (0 : ℝ)..s.L, (s.h z - b) ^ 2) =
      s.J - 2 * b * s.w + s.L * b ^ 2 := by
  have he (z : ℝ) : (s.h z - b) ^ 2 = s.h z ^ 2 - 2 * b * s.h z + b ^ 2 := by ring
  simp only [he]
  have hc : Continuous (fun z ↦ s.h z ^ 2 - 2 * b * s.h z) :=
    (hs.h_cont.pow 2).sub (continuous_const.mul hs.h_cont)
  rw [integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
    integral_sub (f := fun z ↦ s.h z ^ 2) (g := fun z ↦ 2 * b * s.h z)
      ((hs.h_cont.pow 2).intervalIntegrable _ _) ((hs.h_cont.intervalIntegrable _ _).const_mul _),
    integral_const_mul, integral_const, smul_eq_mul, sub_zero]
  rfl

theorem J_square : s.w ^ 2 ≤ t.L * t.J := by
  have hh := integral_nonneg (μ := MeasureTheory.volume) (f := fun z ↦ (t.h z - t.w / t.L) ^ 2)
    H.act.time.1.le (fun _ _ ↦ sq_nonneg _)
  rw [deviation H.act, H.score] at hh
  have := H.act.time.1
  field_simp at hh
  linarith only [hh]

theorem gap_point (hx : x ∈ Icc (0 : ℝ) s.L) :
    (s.h x - 1) ^ 2 ≤ (t.h x - 1) ^ 2 +
      2 * s.p * budget * (s.h x ^ 3 - s.h x ^ 2) := by
  have he : s.h x - t.h x ≤ s.h x ^ 2 * (s.p * budget) := by
    have := H.act.h_pos x
    rw [H.first_identity hx.1]
    exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ H.rho_nonneg).trans (H.B_le hx)) (sq_nonneg _))
  linarith only [sq_nonneg (s.h x - t.h x),
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (H.nom.one_le hx.2))]

theorem J_lower : s.J - s.eta t - 2 * s.p * budget * (s.K - s.J) ≤ t.J := by
  have hc : Continuous (fun z ↦ (t.h z - 1) ^ 2) := (H.act.h_cont.sub continuous_const).pow 2
  have hd : Continuous (fun z ↦ s.h z ^ 3 - s.h z ^ 2) :=
    (H.nom.h_cont.pow 3).sub (H.nom.h_cont.pow 2)
  have he : (∫ z in (0 : ℝ)..s.L, (s.h z - 1) ^ 2) ≤
      ∫ z in (0 : ℝ)..s.L, (t.h z - 1) ^ 2 + 2 * s.p * budget * (s.h z ^ 3 - s.h z ^ 2) := by
    refine integral_mono_on H.nom.time.1.le
      (((H.nom.h_cont.sub continuous_const).pow 2).intervalIntegrable _ _)
      ((hc.add (continuous_const.mul hd)).intervalIntegrable _ _) (fun _ hx ↦ H.gap_point hx)
  rw [deviation H.nom, integral_add (hc.intervalIntegrable _ _)
    ((hd.intervalIntegrable _ _).const_mul _), integral_const_mul,
    integral_sub (f := fun z ↦ s.h z ^ 3) (g := fun z ↦ s.h z ^ 2)
      ((H.nom.h_cont.pow 3).intervalIntegrable _ _) ((H.nom.h_cont.pow 2).intervalIntegrable _ _)] at he
  have ht : (∫ z in (0 : ℝ)..s.L, (t.h z - 1) ^ 2) ≤
      ∫ z in (0 : ℝ)..t.L, (t.h z - 1) ^ 2 := by
    rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 s.L)
      (hc.intervalIntegrable s.L t.L)]
    exact le_add_of_nonneg_right (integral_nonneg H.order fun _ _ ↦ sq_nonneg _)
  rw [deviation H.act, H.score] at ht
  unfold J K eta areaTo at *
  linarith only [he, ht]

theorem tail_h_le {r : ℝ} (hr : s.rho t ≤ r) (hr' : r < 1) (hx : s.L ≤ x) :
    t.h x ≤ 1 / (1 - r) := by
  refine (H.act.h_anti hx).trans ?_
  rw [h_eq, one_div]
  apply inv_anti₀ (sub_pos.mpr hr')
  rw [H.prob]
  exact sub_le_sub_left hr 1

theorem common_h_le {r h : ℝ} (hr : s.rho t ≤ r) (hh : s.h 0 ≤ h)
    (hr' : r * h < 1) (hx : x ∈ Icc (0 : ℝ) s.L) :
    t.h x ≤ 1 / (1 - r * h) * s.h x := by
  have h₀ := H.B_nonneg hx
  have hs := H.nom.h_pos x
  have ht := H.act.h_pos x
  have hr₀ := H.rho_nonneg.trans hr
  have hu := mul_le_mul hr ((H.nom.h_anti hx.1).trans hh) hs.le hr₀
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (sub_pos.mpr hr')]
  have hd := H.h_difference hx.1
  unfold Y at hd
  linarith only [hd, mul_le_mul_of_nonneg_right hu ht.le,
    mul_nonneg (mul_pos hs ht).le h₀]

theorem J_gap : s.J - s.w - s.eta t - 2 * s.p * budget * (s.K - s.J) ≤ t.J - t.w := by
  rw [H.score]
  linarith only [H.J_lower]

end ProphetSeparation.Calibration.Slice.Shift
