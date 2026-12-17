module

public import ProphetSeparation.Calibration.Spline
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Midpoint and trapezoid inequalities by reflection

Pair each argument with its reflection in the center of a panel.
For convex integrands the pair lies above twice the midpoint and
below the sum at the endpoints. The reflection formula also works
for a ratio with the opposite curvature.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open intervalIntegral Interpolation

/-- Chord condition on a closed interval. -/
def Chord (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ p ∈ Icc (0 : ℝ) 1,
    f (mix p x y) ≤ mix p (f x) (f y)

variable {f : ℝ → ℝ} {a b c d x : ℝ}

theorem reflect_mem (hx : x ∈ Icc a b) : a + b - x ∈ Icc a b :=
  ⟨by linarith only [hx.2], by linarith only [hx.1]⟩

theorem reflected_sum (hf : Continuous f) (a b : ℝ) :
    (∫ z in a..b, f z + f (a + b - z)) = 2 * ∫ z in a..b, f z := by
  have ht : Continuous (fun z ↦ f (a + b - z)) := hf.comp (continuous_const.sub continuous_id)
  rw [integral_add (hf.intervalIntegrable _ _) (ht.intervalIntegrable _ _),
    integral_comp_sub_left, add_sub_cancel_right, add_sub_cancel_left, two_mul]

theorem pair_upper (hf : Continuous f) (hab : a ≤ b)
    (h : ∀ z ∈ Icc a b, f z + f (a + b - z) ≤ c) :
    (∫ z in a..b, f z) ≤ (b - a) * c / 2 := by
  have ht : Continuous (fun z ↦ f z + f (a + b - z)) :=
    hf.add (hf.comp (continuous_const.sub continuous_id))
  have he : (∫ z in a..b, f z + f (a + b - z)) ≤ ∫ _ in a..b, c :=
    integral_mono_on hab (ht.intervalIntegrable _ _) intervalIntegrable_const h
  rw [reflected_sum hf, integral_const, smul_eq_mul] at he
  linarith only [he]

theorem pair_lower (hf : Continuous f) (hab : a ≤ b)
    (h : ∀ z ∈ Icc a b, 2 * c ≤ f z + f (a + b - z)) :
    (b - a) * c ≤ ∫ z in a..b, f z := by
  have ht : Continuous (fun z ↦ f z + f (a + b - z)) :=
    hf.add (hf.comp (continuous_const.sub continuous_id))
  have he : (∫ _ in a..b, 2 * c) ≤ ∫ z in a..b, f z + f (a + b - z) :=
    integral_mono_on hab intervalIntegrable_const (ht.intervalIntegrable _ _) h
  rw [reflected_sum hf, integral_const, smul_eq_mul] at he
  linarith only [he]

theorem mix_of_point (hab : a < b) (hx : x ∈ Icc a b) :
    ∃ p ∈ Icc (0 : ℝ) 1, x = mix p a b := by
  refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 a)⟩, ?_⟩
  rw [mix_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  ring

theorem Chord.restrict (h : Chord f a b) (ha : a ≤ c) (hb : d ≤ b) : Chord f c d :=
  fun _ hx _ hy ↦ h _ (Icc_subset_Icc ha hb hx) _ (Icc_subset_Icc ha hb hy)

theorem Chord.midpoint (h : Chord f a b) (hf : Continuous f) (hab : a ≤ b) :
    (b - a) * f ((a + b) / 2) ≤ ∫ z in a..b, f z := by
  apply pair_lower hf hab
  intro z hz
  have he := h z hz _ (reflect_mem hz) (1 / 2) (by constructor <;> norm_num)
  rw [show mix (1 / 2) z (a + b - z) = (a + b) / 2 by unfold mix; ring] at he
  unfold mix at he
  linarith only [he]

theorem Chord.trapezoid (h : Chord f a b) (hf : Continuous f) (hab : a ≤ b) :
    (∫ z in a..b, f z) ≤ (b - a) * (f a + f b) / 2 := by
  rcases hab.eq_or_lt with rfl | hl
  · simp
  apply pair_upper hf hab
  intro z hz
  obtain ⟨p, hp, rfl⟩ := mix_of_point hl hz
  have hm := h a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab)
  have he := hm p hp
  have ht := hm (1 - p) ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  rw [show a + b - mix p a b = mix (1 - p) a b by unfold mix; ring]
  unfold mix at *
  linarith only [he, ht]

end ProphetSeparation.Calibration
