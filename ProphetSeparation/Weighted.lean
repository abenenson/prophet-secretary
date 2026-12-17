module

public import ProphetSeparation.Elapsed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine weights for the remaining-time estimate
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace Clock

/-- Weight as a function of the normalized residual clock. -/
def affineWeight (a b x : ℝ) : ℝ := a + b * x

def first (a b x : ℝ) : ℝ := a * x + b * x ^ 2 / 2

/-- Primitive of the squared weight, vanishing at zero. -/
def second (a b x : ℝ) : ℝ := a ^ 2 * x + a * b * x ^ 2 + b ^ 2 * x ^ 3 / 3

theorem first_deriv (a b x : ℝ) : HasDerivAt (first a b) (affineWeight a b x) x := by
  have d := hasDerivAt_id' x
  convert (d.const_mul a).add (((d.pow 2).const_mul b).div_const 2) using 1
  · rfl
  norm_num [affineWeight]
  ring

theorem second_deriv (a b x : ℝ) :
    HasDerivAt (second a b) ((affineWeight a b x) ^ 2) x := by
  have d := hasDerivAt_id' x
  convert ((d.const_mul (a ^ 2)).add ((d.pow 2).const_mul (a * b))).add
    (((d.pow 3).const_mul (b ^ 2)).div_const 3) using 1
  · rfl
  norm_num [affineWeight]
  ring

namespace Schedule

variable {n : ℕ} {I : Instance n} {w : Selector n} {c : ℝ} (s : Schedule I w c)

/-- Integral in physical time of the primitive of the squared weight. -/
def moment (a b t : ℝ) : ℝ := ∫ u in 0..t, second a b (s.coord u)

theorem moment_deriv (a b t : ℝ) :
    HasDerivAt (s.moment a b) (second a b (s.coord t)) t := by
  have hf : Continuous fun u ↦ second a b (s.coord u) :=
    continuous_iff_continuousAt.mpr fun u ↦
      ((second_deriv a b _).comp u (s.coord_deriv u)).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem moment_zero (a b : ℝ) : s.moment a b 0 = 0 := by
  simp [moment]

private theorem weight_square {σ O r t u σt v v' y h : ℝ} (hO : 0 ≤ O) (hσ : 0 ≤ σ)
    (hs : r * (t - u) ≤ σt - σ) (hc : 0 < c) :
    2 * r * h * y * (v * (σ * O / c)) - (r * h) ^ 2 * (O / c) ≤
      y ^ 2 * ((r * v' + (σt - r * (t - u)) * (v ^ 2 * (σ * O / c))) - r * v') := by
  have he := mul_nonneg (sq_nonneg (y * v * σ - r * h)) (div_nonneg hO hc.le)
  have hf := mul_le_mul_of_nonneg_right (show σ ≤ σt - r * (t - u) by linarith)
    (mul_nonneg (sq_nonneg (y * v)) (div_nonneg (mul_nonneg hσ hO) hc.le))
  simp only [div_eq_mul_inv] at *
  linarith only [he, hf]

/-- Integrated square estimate before cancelling the label's credited mass. -/
theorem weighted (i : Fin n) (hc : 0 < c) {t h : ℝ} (ht : 0 ≤ t)
    (hk : s.coord t = h) (a b : ℝ) (hw : first a b h = h) :
    let r := rate I s.x i t
    let y := s.part t i
    r * h ^ 2 * y ≤ y ^ 2 * (survival I s.x i t * second a b h - r * s.moment a b t) := by
  intro r y
  let σ := survival I s.x i t
  let f (u : ℝ) := 2 * r * h * y * first a b (s.coord u) - (r * h) ^ 2 * (area I s.x i u / c)
  let g (u : ℝ) := y ^ 2 * ((σ - r * (t - u)) * second a b (s.coord u) - r * s.moment a b u)
  have df (u : ℝ) : HasDerivAt f
      (2 * r * h * y * (affineWeight a b (s.coord u) * (s.live u / c)) -
        (r * h) ^ 2 * (others I s.x i u / c)) u :=
    (((first_deriv a b _).comp u (s.coord_deriv u)).const_mul _).fun_sub
      (((s.area_deriv i u).div_const c).const_mul _)
  have dg (u : ℝ) : HasDerivAt g (y ^ 2 *
      ((r * second a b (s.coord u) + (σ - r * (t - u)) *
        (affineWeight a b (s.coord u) ^ 2 * (s.live u / c))) - r * second a b (s.coord u))) u := by
    have dh : HasDerivAt (fun v ↦ σ - r * (t - v)) r u := by
      convert (((hasDerivAt_id' u).const_sub t).const_mul r).const_sub σ using 1
      ring
    exact ((dh.fun_mul ((second_deriv a b _).comp u (s.coord_deriv u))).fun_sub
      ((s.moment_deriv a b u).const_mul r)).const_mul _
  have h0 : f 0 ≤ g 0 := by simp [f, g, s.coord_zero, s.moment_zero, area, first, second]
  have he : f t ≤ g t := by
    refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (fun u _ ↦ (df u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (df u).hasDerivWithinAt) h0
      (fun u _ ↦ (dg u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (dg u).hasDerivWithinAt) ?_ ⟨ht, le_rfl⟩
    intro u hu
    rw [s.live_eq i]
    exact weight_square (s.others_pos i hu.1).le (s.survival_pos i hu.1).le
      (s.survival_diff i hu.2.le) hc
  have ha : r * (area I s.x i t / c) = y := (mul_div_assoc _ _ _).symm
  dsimp only [f, g, σ] at he
  rw [hk, hw] at he
  linarith only [he, congrArg (fun x ↦ r * h ^ 2 * x) ha]

/-- One-label estimate for any affine weight of unit average. -/
theorem affine_bound (i : Fin n) (hc : 0 < c) {t h : ℝ} (ht : 0 ≤ t)
    (hk : s.coord t = h) (hh : 0 < h) (a b : ℝ) (hw : first a b h = h) :
    let r := rate I s.x i t
    let y := s.part t i
    r * (h ^ 2 + y * s.moment a b t) ≤ survival I s.x i t * y * second a b h := by
  intro r y
  rcases (s.part_nonneg i ht).eq_or_lt with he | he
  · have hr : r = 0 := by
      have hp := (mul_pos hc hh).trans_le ((s.coord_eq hc hk).ge.trans (s.clock_le_area i ht))
      have hm := s.mul_part hc t i
      rw [← he, mul_zero] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_right hp.ne'
    rw [hr, show y = 0 from he.symm]
    simp
  · apply le_of_mul_le_mul_left _ (show 0 < y from he)
    have hq := s.weighted i hc ht hk a b hw
    dsimp only [r, y]
    linarith only [hq]

end Schedule
end Clock

end ProphetSeparation
