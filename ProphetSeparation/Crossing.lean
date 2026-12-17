module

public import ProphetSeparation.Weighted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first interval where a reference clock can be exceeded
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace Clock
open Set Interpolation

/-- At a first crossing, one of the endpoints must violate the derivative bound.
The alternative on the right also controls the earlier values of the excess. -/
theorem crossing {l r : ℝ} {f z d : ℝ → ℝ} (hlr : l < r) (hf : f l ≤ 0)
    (hz : StrictMonoOn z (Icc l r))
    (hs : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x < y →
      ∃ v ∈ Ioo x y, f y - f x = (z y - z x) * d v)
    (hd : ∀ v ∈ Icc l r, ∀ u ∈ Icc l v, d u ≤ max (d l) (d v))
    (hp : ∃ x ∈ Icc l r, 0 < f x) :
    (0 < d l ∧ -(z r - z l) * d l ≤ f l) ∨
    (0 < d r ∧ 0 < f r ∧ f r ≤ (z r - z l) * d r ∧
      ∀ x ∈ Icc l r, f x ≤ f r) := by
  have hL := Set.left_mem_Icc.mpr hlr.le
  have hR := Set.right_mem_Icc.mpr hlr.le
  by_cases h : 0 < d l ∧ -(z r - z l) * d l ≤ f l
  · exact Or.inl h
  have hpos (x : ℝ) (hx : x ∈ Icc l r) (hp : 0 < f x) :
      ∃ v ∈ Ioo l x, f x - f l = (z x - z l) * d v ∧ d l < d v ∧ 0 < d v := by
    have hlt := lt_of_le_of_ne hx.1 (fun e ↦ (hf.trans_lt hp).ne (congrArg f e))
    obtain ⟨v, hv, he⟩ := hs l hL x hx hlt
    have hv0 : 0 < d v := pos_of_mul_pos_right
      (he ▸ sub_pos.mpr (hf.trans_lt hp)) (sub_nonneg.mpr (hz hL hx hlt).le)
    refine ⟨v, hv, he, ?_, hv0⟩
    by_contra! hle
    apply h ⟨hv0.trans_le hle, ?_⟩
    have he' := mul_le_mul (sub_le_sub (hz.monotoneOn hx hR hx.2) (le_refl (z l))) hle
      hv0.le (sub_nonneg.mpr (hz hL hR hlr).le)
    linarith only [he, he', hp]
  obtain ⟨x, hx, hp⟩ := hp
  have hmax (x : ℝ) (hx : x ∈ Icc l r) (hp : 0 < f x) : f x ≤ f r := by
    by_contra! hgt
    have hlt := lt_of_le_of_ne hx.2 (fun e ↦ hgt.ne (congrArg f e.symm))
    obtain ⟨v, hv, _, hdv, hv0⟩ := hpos x hx hp
    obtain ⟨u, hu, he⟩ := hs x hx r hR hlt
    have hdu := hd u ⟨hx.1.trans hu.1.le, hu.2.le⟩ v ⟨hv.1.le, hv.2.le.trans hu.1.le⟩
    have hle := (le_max_iff.mp hdu).resolve_left hdv.not_ge
    have ht := mul_pos (sub_pos.mpr (hz hx hR hlt)) (hv0.trans_le hle)
    linarith only [he, ht, hgt]
  have hr := hp.trans_le (hmax x hx hp)
  obtain ⟨v, hv, he, hdv, hv0⟩ := hpos r hR hr
  have hle := (le_max_iff.mp (hd r hR v ⟨hv.1.le, hv.2.le⟩)).resolve_left hdv.not_ge
  refine Or.inr ⟨hv0.trans_le hle, hr, ?_, fun u hu ↦ ?_⟩
  · linarith only [hf, he, mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (hz hL hR hlr).le)]
  · rcases le_or_gt (f u) 0 with h0 | h0
    · exact h0.trans hr.le
    exact hmax u hu h0

namespace Schedule

variable {n : ℕ} {I : Instance n} {w : Selector n} {c : ℝ} (s : Schedule I w c)
  {l r : ℝ}

theorem secant (hc : 0 < c) {f d : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (s.live t / c * d t) t)
    (hl : 0 ≤ l) (hr : l < r) :
    ∃ v ∈ Ioo l r, f r - f l = (s.coord r - s.coord l) * d v := by
  obtain ⟨v, hv, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun t ↦ s.live t / c * d t) hr
    (fun t ht ↦ (hf t (hl.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf t (hl.trans ht.1.le)) s.coord (fun t ↦ s.live t / c)
    (fun t _ ↦ (s.coord_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ s.coord_deriv t)
  refine ⟨v, hv, mul_right_cancel₀ (div_pos (s.live_pos (hl.trans hv.1.le)) hc).ne' ?_⟩
  rw [← he]
  ring

theorem coord_mix (hc : 0 < c) (hl : 0 ≤ l) (hr : l ≤ r)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    s.coord (mix p l r) ≤ mix p (s.coord l) (s.coord r) := by
  let u := mix p l r
  have hu : u ∈ Icc l r := mix_mem hp hr
  have hm (x y : ℝ) (hy : x < y) :
      ∃ v ∈ Ioo x y, s.coord y - s.coord x = s.live v / c * (y - x) := by
    obtain ⟨v, hv, he⟩ := exists_hasDerivAt_eq_slope s.coord (fun v ↦ s.live v / c) hy
      (fun t _ ↦ (s.coord_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ s.coord_deriv t)
    exact ⟨v, hv, ((eq_div_iff (sub_pos.mpr hy).ne').mp he).symm⟩
  have hl' : s.coord u - s.coord l ≤ s.live u / c * (u - l) := by
    rcases hu.1.eq_or_lt with he | hlt
    · simp [he]
    obtain ⟨v, hv, he⟩ := hm l u hlt
    rw [he]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (s.live_mono (hl.trans hv.1.le) (hl.trans hu.1) hv.2.le) hc.le) (sub_nonneg.mpr hu.1)
  have hr' : s.live u / c * (r - u) ≤ s.coord r - s.coord u := by
    rcases hu.2.eq_or_lt with he | hlt
    · simp [he]
    obtain ⟨v, hv, he⟩ := hm u r hlt
    rw [he]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (s.live_mono (hl.trans hu.1) ((hl.trans hu.1).trans hv.1.le) hv.1.le) hc.le)
      (sub_nonneg.mpr hu.2)
  have h1 := mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hp.2)
  have h2 := mul_le_mul_of_nonneg_left hr' hp.1
  dsimp only [u, mix] at *
  linarith only [h1, h2]

theorem deviation_max (hc : 0 < c) (hl : 0 ≤ l) {u : ℝ} (hu : u ∈ Icc l r)
    (a b : ℝ) (hb : b ≤ 0) :
    let d := fun v ↦ c / s.live v - (a + b * s.coord v)
    d u ≤ max (d l) (d r) := by
  intro d
  rcases (hu.1.trans hu.2).eq_or_lt with he | hr
  · rw [show u = l by linarith [hu.1, hu.2]]
    exact le_max_left _ _
  let p := (u - l) / (r - l)
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hr.le),
      (div_le_one (sub_pos.mpr hr)).mpr (sub_le_sub hu.2 le_rfl)⟩
  have he : mix p l r = u := by
    rw [mix_eq, show p = _ from rfl, div_mul_cancel₀ _ (sub_pos.mpr hr).ne', add_sub_cancel]
  have hi := mul_le_mul_of_nonneg_left (s.inv_live_mix hl hr.le hp) hc.le
  have hz := mul_le_mul_of_nonpos_left (s.coord_mix hc hl hr.le hp) hb
  rw [he] at hi hz
  have hm := mix_mono hp (le_max_left (d l) (d r)) (le_max_right (d l) (d r))
  have hid (x : ℝ) : mix p x x = x := by unfold mix; ring
  rw [hid] at hm
  apply le_trans _ hm
  simp only [d, mix, div_eq_mul_inv] at hi hz ⊢
  linarith only [hi, hz]

end Schedule
end Clock

end ProphetSeparation
