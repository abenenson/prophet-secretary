module

public import ProphetSeparation.WidthBarrier.Existence.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of trajectories

The error need only be estimated on the old paths, even when both laws change.
`compare_paths` controls both errors. `trajectories_mono` treats ordered inputs.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real

variable {h : ℝ}

theorem scalar_error {u v du dv : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (du t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt v (dv t) (Icc 0 1) t)
    (h₀ : u 0 ≤ v 0)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, v t < u t → du t ≤ dv t + e) (hh : h ∈ Icc (0:ℝ) 1) :
    u h - v h ≤ e*h := by
  have dc (t : ℝ) : HasDerivWithinAt (fun t ↦ e*t) e (Icc 0 1) t := by
    simpa using ((hasDerivAt_id' t).const_mul e).hasDerivWithinAt (s := Icc 0 1)
  rw [sub_le_iff_le_add']
  refine scalar_le hu (fun t ht ↦ (hv t ht).add (dc t)) (by simpa using h₀) ?_ hh
  exact fun t ht hl ↦ hd _ ht ((le_add_of_nonneg_right (mul_nonneg he ht.1.le)).trans_lt hl)

variable (g : RunningGame)

/-- Test the new gain only on the comparison paths. -/
theorem compare_paths {x y : ℝ → ℝ} {G : ℝ → ℝ} {a e : ℝ}
    (x₀ : x 0 = 0) (y₀ : y 0 = a)
    (dx : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt x (G (x t)) (Icc 0 1) t)
    (dy : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun r ↦ y r * r)
      (max a (x t) + t * G (y t)) (Icc 0 1) t)
    (he : 0 ≤ e) (ha : |g.a - a| ≤ e)
    (gx : ∀ t ∈ Icc (0:ℝ) 1, |streamGain g (x t) - G (x t)| ≤ e)
    (gy : ∀ t ∈ Icc (0:ℝ) 1, |streamGain g (y t) - G (y t)| ≤ e)
    (hh : h ∈ Icc (0:ℝ) 1) :
    |g.X h - x h| ≤ e*h ∧ |g.Y h - y h| ≤ 2*e := by
  have u (t) (ht : t ∈ Icc (0:ℝ) 1) : |g.X t - x t| ≤ e*t := by
    apply abs_sub_le_iff.mpr
    constructor
    · refine scalar_error he (fun s hs ↦ X_gain_deriv g hs) dx (by rw [x₀, g.X_zero]) ?_ ht
      intro s hs hl
      linarith [(abs_le.mp (gx s (Ioo_subset_Icc_self hs))).2, gain_anti g hl.le]
    · refine scalar_error he dx (fun s hs ↦ X_gain_deriv g hs) (by rw [x₀, g.X_zero]) ?_ ht
      intro s hs hl
      linarith [(abs_le.mp (gx s (Ioo_subset_Icc_self hs))).1, gain_anti g hl.le]
  refine ⟨u h hh, ?_⟩
  rcases hh.1.eq_or_lt with h0 | hp
  · subst h
    rw [y₀, RunningGame.Y, ite_eq_left rfl]
    linarith
  have hm (s) (hs : s ∈ Icc (0:ℝ) 1) :
      |max g.a (g.X s) - max a (x s)| ≤ e :=
    (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le ha ((u s hs).trans (mul_le_of_le_one_right he hs.2)))
  have dw := fun t ht ↦ weighted_gain_deriv g (h := t) ht
  have hq : 0 ≤ 2*e := by linarith
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, ← weighted_all g hh]
  apply abs_sub_le_iff.mpr
  constructor
  · refine scalar_error (v := fun r ↦ y r * r) hq dw dy (by simp [g.weighted_zero]) ?_ hh
    intro s hs hl
    have hi := Ioo_subset_Icc_self hs
    rw [weighted_all g hi] at hl
    have hle := gain_anti g (lt_of_mul_lt_mul_right hl hs.1.le).le
    have hb := (abs_le.mp (gy s hi)).2
    linarith [mul_le_mul_of_nonneg_left hle hs.1.le,
      mul_le_mul_of_nonneg_left hb hs.1.le, (abs_le.mp (hm s hi)).2,
      mul_le_of_le_one_left he hs.2.le]
  · refine scalar_error (u := fun r ↦ y r * r) hq dy dw (by simp [g.weighted_zero]) ?_ hh
    intro s hs hl
    have hi := Ioo_subset_Icc_self hs
    rw [weighted_all g hi] at hl
    have hle := gain_anti g (lt_of_mul_lt_mul_right hl hs.1.le).le
    have hb := (abs_le.mp (gy s hi)).1
    linarith [mul_le_mul_of_nonneg_left hle hs.1.le,
      mul_le_mul_of_nonneg_left hb hs.1.le, (abs_le.mp (hm s hi)).1,
      mul_le_of_le_one_left he hs.2.le]

theorem weighted_product_deriv (hh : h ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun r ↦ g.Y r * r)
      (max g.a (g.X h) + h * streamGain g (g.Y h)) (Icc 0 1) h :=
  (weighted_gain_deriv g hh).congr (fun _ ht ↦ (weighted_all g ht).symm) (weighted_all g hh).symm

/-- A uniform perturbation estimate for the two trajectories. -/
theorem trajectories_bound (f g : RunningGame) {e : ℝ} (he : 0 ≤ e) (ha : |f.a-g.a| ≤ e)
    (hg : ∀ z, 0 ≤ z → |streamGain f z - streamGain g z| ≤ e) (hh : h ∈ Icc (0:ℝ) 1) :
    |f.X h - g.X h| ≤ e*h ∧ |f.Y h - g.Y h| ≤ 2*e :=
  compare_paths f g.X_zero (by simp [RunningGame.Y] : g.Y 0 = g.a)
    (fun _ ht ↦ X_gain_deriv g ht) (fun _ ht ↦ weighted_product_deriv g ht) he ha
    (fun _ ht ↦ hg _ (g.X_bounds ht).1) (fun _ ht ↦ hg _ (g.Y_bounds ht).1) hh

/-- Increasing the sure price and the gain increases both values. -/
theorem trajectories_mono (f g : RunningGame) (ha : f.a ≤ g.a)
    (hg : ∀ z, 0 ≤ z → streamGain f z ≤ streamGain g z) (hh : h ∈ Icc (0:ℝ) 1) :
    f.X h ≤ g.X h ∧ f.Y h ≤ g.Y h := by
  have hx (t) (ht : t ∈ Icc (0:ℝ) 1) : f.X t ≤ g.X t := by
    refine scalar_le (fun _ hu ↦ X_gain_deriv f hu) (fun _ hu ↦ X_gain_deriv g hu)
      (by rw [f.X_zero,g.X_zero]) ?_ ht
    intro s hs hl
    exact (gain_anti f hl.le).trans (hg _ (g.X_bounds (Ioo_subset_Icc_self hs)).1)
  refine ⟨hx h hh, ?_⟩
  rcases hh.1.eq_or_lt with h0 | hp
  · subst h; simpa [RunningGame.Y] using ha
  apply le_of_mul_le_mul_right _ hp
  rw [← weighted_all f hh, ← weighted_all g hh]
  refine scalar_le (fun _ hu ↦ weighted_gain_deriv f hu) (fun _ hu ↦ weighted_gain_deriv g hu)
    (by rw [f.weighted_zero,g.weighted_zero]) ?_ hh
  intro s hs hl
  have hi := Ioo_subset_Icc_self hs
  rw [weighted_all f hi, weighted_all g hi] at hl
  exact add_le_add (max_le_max ha (hx s hi)) (mul_le_mul_of_nonneg_left
    ((gain_anti f (lt_of_mul_lt_mul_right hl hs.1.le).le).trans (hg _ (g.Y_bounds hi).1)) hs.1.le)

end ProphetSeparation.WidthBarrier
