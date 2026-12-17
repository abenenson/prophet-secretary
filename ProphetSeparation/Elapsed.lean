module

public import ProphetSeparation.Trapezoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elapsed time and the probability that a label survives
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace Clock.Schedule

open Set Finset Interpolation

variable {n : ℕ} {I : Instance n} {w : Selector n} {c : ℝ} (s : Schedule I w c)
  {t T h : ℝ}

theorem area_chord (i : Fin n) (ht : 0 ≤ t) {x : ℝ} (hx : t ≤ x) (hT : x ≤ T) :
    (T - t) * (area I s.x i x - area I s.x i t) ≤
      (x - t) * (area I s.x i T - area I s.x i t) := by
  have hf := others_continuous I s.x i
  have hl : (T - x) * others I s.x i x ≤ area I s.x i T - area I s.x i x := by
    unfold area
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hc := ht.trans hx
    calc
      _ = ∫ _u in x..T, others I s.x i x := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := intervalIntegral.integral_mono_on hT intervalIntegrable_const
        (hf.intervalIntegrable _ _) fun _ hu ↦ s.others_mono i hc (hc.trans hu.1) hu.1
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_left (s.area_sub_le i ht hx) (sub_nonneg.mpr hT)]

theorem elapsed_reflect (i : Fin n) (ht : 0 ≤ t) (hlt : t < T)
    (he : survival I s.x i T = 1) {u : ℝ} (hu : u ∈ Icc t T) :
    (1 + survival I s.x i t) * (others I s.x i u + others I s.x i (t + T - u)) ≤
      2 * (s.live u + s.live (t + T - u)) := by
  let p := (u - t) / (T - t)
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hlt.le),
      (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub hu.2 le_rfl)⟩
  have hq : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  have hu' : mix p t T = u := by
    rw [mix_eq, show p = _ from rfl, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne', add_sub_cancel]
  have hv' : mix (1 - p) t T = t + T - u := by rw [← hu']; unfold mix; ring
  have hs := s.survival_mix (l := t) (r := T) i hp
  have hs' := s.survival_mix (l := t) (r := T) i hq
  rw [hu', he] at hs
  rw [hv', he] at hs'
  have ha : 1 + survival I s.x i t ≤ survival I s.x i u + survival I s.x i (t + T - u) := by
    unfold mix at hs hs'
    linarith only [hs, hs']
  have h0 := ht.trans hu.1
  have h1 : 0 ≤ t + T - u := by linarith [hu.2]
  apply le_trans (mul_le_mul_of_nonneg_right ha
    (add_nonneg (s.others_pos i h0).le (s.others_pos i h1).le))
  rw [s.live_eq i, s.live_eq i]
  rcases le_total u (t + T - u) with h | h
  · linarith only [mul_nonneg (sub_nonneg.mpr (survival_mono I s.x i h))
      (sub_nonneg.mpr (s.others_mono i h0 h1 h))]
  · linarith only [mul_nonneg (sub_nonneg.mpr (survival_mono I s.x i h))
      (sub_nonneg.mpr (s.others_mono i h1 h0 h))]

theorem elapsed_area (i : Fin n) (ht : 0 ≤ t) (hlt : t < T)
    (he : survival I s.x i T = 1) :
    (1 + survival I s.x i t) * (area I s.x i T - area I s.x i t) ≤
      2 * (s.clock T - s.clock t) := by
  have hf := others_continuous I s.x i
  have hg := s.live_continuous
  have hh : Continuous fun u : ℝ ↦ t + T - u := continuous_const.sub continuous_id
  have hf' : Continuous fun u ↦ others I s.x i (t + T - u) := hf.comp hh
  have hg' : Continuous fun u ↦ s.live (t + T - u) := hg.comp hh
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hlt.le
    ((continuous_const.mul (hf.add hf')).intervalIntegrable _ _)
    ((continuous_const.mul (hg.add hg')).intervalIntegrable _ _)
    (fun _ hu ↦ s.elapsed_reflect i ht hlt he hu)
  simp only [Pi.mul_apply, Pi.add_apply] at hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hf'.intervalIntegrable _ _),
    intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hg'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_left,
    add_sub_cancel_right, add_sub_cancel_left] at hi
  unfold area clock
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  linarith only [hi]

theorem elapsed_share (hc : 0 < c) (i : Fin n) (ht : 0 ≤ t) (hT : s.clock T = c)
    (h0 : 0 ≤ T) :
    (T - t) * (c * (s.bid t i - s.part t i)) ≤
      (1 - survival I s.x i t) * (area I s.x i T - area I s.x i t) := by
  rw [mul_sub c, s.mul_part hc, survival, sub_sub_cancel]
  unfold bid rate Law.mean
  rw [Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine sum_le_sum fun v hv ↦ ?_
  by_cases h : t < s.x i v
  · have ha := s.area_chord i ht h.le (s.duration_le h0 hT.ge i v)
    rw [s.exactArea] at ha
    simp only [ite_eq_left h, mul_one, max_eq_left (sub_nonneg.mpr h.le)]
    linarith only [mul_le_mul_of_nonneg_left ha ((I i).mass_nonneg v hv)]
  · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

/-- Survival bound in terms of the time elapsed since the first arrival window. -/
theorem elapsed (hc : 0 < c) (i : Fin n) (ht : 0 ≤ t) (hk : s.clock t = c * h)
    (hh : h < 1) (hT : s.clock T = c) (h0 : 0 ≤ T) :
    (T - t) * (s.bid t i - s.part t i) * (1 + survival I s.x i t) ≤
      2 * (1 - h) * (1 - survival I s.x i t) := by
  have hl : t < T := by
    apply (s.clock_strict.lt_iff_lt ht h0).mp
    rw [hk, hT]
    exact mul_lt_of_lt_one_right hc hh
  have hb := s.elapsed_area i ht hl (survival_end I s.x (s.duration_le h0 hT.ge) i)
  rw [hk, hT] at hb
  have ha := mul_le_mul_of_nonneg_left (s.elapsed_share hc i ht hT h0)
    (add_nonneg zero_le_one (s.survival_pos i ht).le)
  apply le_of_mul_le_mul_left _ hc
  linarith only [ha, mul_le_mul_of_nonneg_left hb
    (sub_nonneg.mpr (survival_le_one I s.x i t))]


/-- A single label accounts for at most the total uncredited mass. -/
theorem gap_le (hc : 0 < c) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    s.bid t i - s.part t i ≤ 1 - s.progress t := by
  have h := single_le_sum (s := Finset.univ)
    (f := fun j ↦ s.bid t j - s.part t j)
    (fun j _ ↦ sub_nonneg.mpr (s.part_le_bid hc j ht)) (mem_univ i)
  rw [sum_sub_distrib] at h
  rw [s.progress_eq hc]
  linarith only [h]

/-- Normalized clock coordinate. -/
def coord (u : ℝ) : ℝ := s.clock u / c

theorem coord_deriv (u : ℝ) : HasDerivAt s.coord (s.live u / c) u := by
  exact (s.clock_deriv u).div_const c

theorem coord_zero : s.coord 0 = 0 := by
  simp [coord, s.clock_zero]

theorem coord_eq (hc : 0 < c) (hk : s.coord t = h) : s.clock t = c * h := by
  rw [← hk, coord, mul_div_cancel₀ _ hc.ne']

theorem coord_strict (hc : 0 < c) : StrictMonoOn s.coord (Set.Ici 0) := by
  exact fun _ ha _ hb hab ↦ div_lt_div_of_pos_right (s.clock_strict ha hb hab) hc

theorem coord_le (hc : 0 < c) (ht : 0 ≤ t) (hk : s.coord t ≤ 1) :
    s.coord t ≤ s.progress t := by
  exact div_le_div_of_nonneg_right (s.clock_le_paid ht ((div_le_one hc).mp hk)) hc.le

end Clock.Schedule

end ProphetSeparation
