module

public import ProphetSeparation.Calibration.SingleCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflection on a score triangle

The inverse survival at two reflected times has product at most
the inverse survival at the lower endpoint. The diagonal integral
of a function against its own tail is half the square of its mean.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Moment

open Set Quadratic Shape intervalIntegral

open MeasureTheory

/-- Remaining integral from a given normalized score to one. -/
def tail (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in x..1, f t

variable {h b : ℝ → ℝ} {x y : ℝ}

theorem tail_cont (hc : ContinuousOn h (Icc 0 1)) : ContinuousOn (tail h) (Icc 0 1) := by
  have hi : IntegrableOn h (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact hc.integrableOn_Icc
  simpa only [uIcc_of_le zero_le_one] using!
    continuousOn_primitive_interval_left hi

theorem tail_deriv (hc : ContinuousOn h (Icc 0 1)) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (tail h) (-h x) x :=
  integral_hasDerivAt_left (int_on hc hx.1.le hx.2.le le_rfl)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (Icc_mem_nhds hx.1 hx.2))

theorem tail_sub (hc : ContinuousOn h (Icc 0 1)) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    tail h y - tail h x = ∫ t in y..x, h t := by
  unfold tail
  exact sub_eq_of_eq_add (integral_add_adjacent_intervals
    (int_on hc hy hyx hx) (int_on hc (hy.trans hyx) hx le_rfl)).symm

theorem half_square (hc : ContinuousOn h (Icc 0 1)) :
    mean (fun x ↦ h x * tail h x) = mean h ^ 2 / 2 := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun u ↦ -(tail h u ^ 2) / 2) (h x * tail h x) x := by
    convert (((tail_deriv hc hx).pow 2).neg.div_const 2) using 1
    ring
  have ht := tail_cont hc
  have he := integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (((ht.pow 2).neg).div_const 2) hd (int_on (hc.mul ht) le_rfl zero_le_one le_rfl)
  simpa [mean, tail, neg_div] using he

theorem Envelope.reflect (H : Envelope h) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    h x * h (1 + y - x) ≤ h y := by
  have hy' := hyx.trans hx
  have ha : y ≤ 1 + y - x := by linarith
  have hb : 1 + y - x ≤ 1 := by linarith
  have hp := H.pos x ⟨hy.trans hyx, hx⟩
  have hq := H.pos _ ⟨hy.trans ha, hb⟩
  apply (Real.log_le_log_iff (mul_pos hp hq) (H.pos _ ⟨hy, hy'⟩)).mp
  rw [Real.log_mul hp.ne' hq.ne']
  rcases hy'.eq_or_lt with he | he
  · have hx' := le_antisymm hx (he ▸ hyx)
    simp [hx', he, H.terminal]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [H.chord hy hyx hx, H.chord hy ha hb]

theorem Envelope.tail_le (H : Envelope h) (hc : ContinuousOn b (Icc 0 1))
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, h u * b u = 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    tail h y ≤ h y * tail b y := by
  have hr : ContinuousOn (fun x ↦ h (1 + y - x)) (Icc y 1) := by
    refine H.cont.comp (continuousOn_const.sub continuousOn_id) ?_
    intro x hx
    exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1]⟩
  have he := integral_comp_sub_left (a := y) (b := 1) h (1 + y)
  rw [show 1 + y - 1 = y by ring, add_sub_cancel_right] at he
  unfold tail
  rw [← he, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hy.2 (hr.intervalIntegrable_of_Icc hy.2)
    ((int_on hc hy.1 hy.2 le_rfl).const_mul _) ?_
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hy.1.trans hx.1, hx.2⟩
  apply le_of_mul_le_mul_left _ (H.pos x hx')
  rw [mul_left_comm, hi x hx', mul_one]
  exact H.reflect hy.1 hx.1 hx.2

theorem Envelope.triangle (H : Envelope h) (hc : ContinuousOn b (Icc 0 1))
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, h u * b u = 1) :
    mean h ^ 2 ≤ 2 * mean (fun y ↦ h y ^ 2 * tail b y) := by
  have hl : mean (fun y ↦ h y * tail h y) ≤ mean (fun y ↦ h y ^ 2 * tail b y) := by
    refine mean_mono (H.cont.mul (tail_cont H.cont)) ((H.cont.pow 2).mul (tail_cont hc)) ?_
    intro y hy
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.tail_le hc hi hy) (H.pos y hy).le
  rw [half_square H.cont] at hl
  linarith only [hl]

end ProphetSeparation.Calibration.Moment
