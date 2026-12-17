module

public import ProphetSeparation.Interpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time between two residual knots

In remaining time each survival is positive, increasing and concave. Their
reciprocals are decreasing and convex, as is their product. Pairing two reflected
times and integrating bounds the time increment by a trapezoid in clock units.
-/

public noncomputable section

namespace ProphetSeparation
namespace Clock.Schedule

open Interpolation Set Finset

variable {n : ℕ} {I : Instance n} {w : Selector n} {c : ℝ} (s : Schedule I w c)
  {l r p : ℝ}

theorem survival_mix (i : Fin n) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    mix p (survival I s.x i l) (survival I s.x i r) ≤ survival I s.x i (mix p l r) := by
  have he (v : ℝ) : max (s.x i v - mix p l r) 0 ≤
      mix p (max (s.x i v - l) 0) (max (s.x i v - r) 0) := by
    refine max_le ?_ ?_
    · have h := mix_mono hp (le_max_left (s.x i v - l) 0) (le_max_left (s.x i v - r) 0)
      exact le_trans (le_of_eq (by unfold mix; ring)) h
    · simpa [mix] using mix_mono hp (le_max_right (s.x i v - l) 0)
        (le_max_right (s.x i v - r) 0)
  have hmean := sum_le_sum (s := (I i).support) fun v hv ↦
    mul_le_mul_of_nonneg_left (he v) ((I i).mass_nonneg v hv)
  have hdist (v : ℝ) : (I i).mass v *
      mix p (max (s.x i v - l) 0) (max (s.x i v - r) 0) =
      (1 - p) * ((I i).mass v * max (s.x i v - l) 0) +
      p * ((I i).mass v * max (s.x i v - r) 0) := by unfold mix; ring
  simp only [hdist, sum_add_distrib, ← Finset.mul_sum] at hmean
  unfold survival Law.mean
  rw [mix]
  linarith only [hmean]

theorem inv_survival_mix (i : Fin n) (hl : 0 ≤ l) (hr : l ≤ r) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (survival I s.x i (mix p l r))⁻¹ ≤
      mix p (survival I s.x i l)⁻¹ (survival I s.x i r)⁻¹ := by
  have ha := s.survival_pos i hl
  have hb := s.survival_pos i (hl.trans hr)
  have hm := ha.trans_le (mix_mem hp (survival_mono I s.x i hr)).1
  refine (inv_anti₀ hm (s.survival_mix i hp)).trans ?_
  have he := mix_quotient hp (h := 1) (u := 1) zero_le_one zero_le_one ha hb
  simp only [one_mul, one_div] at he
  rw [mix] at he
  conv_rhs => rw [mix]
  linarith only [he]

private theorem mix_prod {ι : Type} [DecidableEq ι] (S : Finset ι)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {x a b : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, 0 ≤ b i) (hm : ∀ i, b i ≤ a i)
    (he : ∀ i, x i ≤ mix p (a i) (b i)) :
    ∏ i ∈ S, x i ≤ mix p (∏ i ∈ S, a i) (∏ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty => simp [mix]
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi]
    have h1 := prod_le_prod₀ (s := S) (fun j _ ↦ hb j) (fun j _ ↦ hm j)
    refine (mul_le_mul (he i) ih (prod_nonneg fun j _ ↦ hx j) ((hx i).trans (he i))).trans ?_
    have h0 := mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
      (mul_nonneg (sub_nonneg.mpr (hm i)) (sub_nonneg.mpr h1))
    unfold mix
    linarith only [h0]

theorem inv_live_mix (hl : 0 ≤ l) (hr : l ≤ r) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (s.live (mix p l r))⁻¹ ≤ mix p (s.live l)⁻¹ (s.live r)⁻¹ := by
  unfold live
  rw [← prod_inv_distrib, ← prod_inv_distrib, ← prod_inv_distrib]
  exact mix_prod _ hp
    (fun i ↦ (inv_pos.mpr (s.survival_pos i (hl.trans (mix_mem hp hr).1))).le)
    (fun i ↦ (inv_pos.mpr (s.survival_pos i (hl.trans hr))).le)
    (fun i ↦ inv_anti₀ (s.survival_pos i hl) (survival_mono I s.x i hr))
    (fun i ↦ s.inv_survival_mix i hl hr hp)

theorem reflected (hl : 0 ≤ l) (hr : l < r) {t : ℝ} (ht : t ∈ Set.Icc l r) :
    4 ≤ ((s.live l)⁻¹ + (s.live r)⁻¹) * (s.live t + s.live (l + r - t)) := by
  let q := (t - l) / (r - l)
  have hd := sub_pos.mpr hr
  have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_one hd).mpr (sub_le_sub ht.2 le_rfl)⟩
  have hq' : 1 - q ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
  have he : mix q l r = t := by
    rw [mix_eq, show q = (t - l) / (r - l) from rfl, div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  have he' : mix (1 - q) l r = l + r - t := by rw [← he]; unfold mix; ring
  have h1 := s.inv_live_mix hl hr.le hq
  have h2 := s.inv_live_mix hl hr.le hq'
  rw [he] at h1
  rw [he'] at h2
  have h3 := s.live_pos (hl.trans ht.1)
  have h4 := s.live_pos (t := l + r - t) (by linarith [ht.2])
  have h5 : (s.live t)⁻¹ + (s.live (l + r - t))⁻¹ ≤ (s.live l)⁻¹ + (s.live r)⁻¹ := by
    unfold mix at h1 h2
    linarith only [h1, h2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 (add_nonneg h3.le h4.le))
  field_simp
  linarith only [sq_nonneg (s.live t - s.live (l + r - t))]

theorem trapezoid (hl : 0 ≤ l) (hr : l ≤ r) :
    r - l ≤ (s.clock r - s.clock l) * ((s.live l)⁻¹ + (s.live r)⁻¹) / 2 := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  let A := (s.live l)⁻¹ + (s.live r)⁻¹
  have hf := s.live_continuous
  have hg : Continuous fun t ↦ s.live (l + r - t) := hf.comp (continuous_const.sub continuous_id)
  have hi : Continuous fun t ↦ A * (s.live t + s.live (l + r - t)) :=
    continuous_const.mul (hf.add hg)
  have he := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hr.le
    (intervalIntegrable_const (c := (4 : ℝ))) (hi.intervalIntegrable _ _)
    (fun _ ht ↦ s.reflected hl hr ht)
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, add_sub_cancel_left] at he
  unfold clock
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  dsimp only [A] at he
  linarith only [he]


/-- Any nonnegative knot in normalized coordinates has a unique clock time. -/
theorem reaches (h : ℝ) (hh : 0 ≤ h) :
    ∃ t, 0 ≤ t ∧ s.clock t = c * h := by
  have he := sub_pos.mpr s.scale.2
  have hp := mul_nonneg s.scale.1 hh
  have ht := div_nonneg hp he.le
  have hu := s.clock_lower ht
  rw [div_mul_cancel₀ _ he.ne'] at hu
  have hc : Continuous s.clock := continuous_iff_continuousAt.mpr fun t ↦
    (s.clock_deriv t).continuousAt
  obtain ⟨t, h0, h1⟩ := intermediate_value_Icc ht hc.continuousOn
    (show c * h ∈ Set.Icc _ _ from ⟨s.clock_zero.le.trans hp, hu⟩)
  exact ⟨t, h0.1, h1⟩

end Clock.Schedule

namespace Clock

/-- An upper bound for the normalized reciprocal survival at one knot. -/
def Knot (c h r : ℝ) : Prop :=
  ∀ {n : ℕ} {I : Instance n} {w : Selector n} (s : Schedule I w c) (t : ℝ),
    0 ≤ t → s.clock t = c * h → c ≤ r * s.live t

/-- A bound on elapsed time at a knot, together with its reciprocal bound. -/
def Budget (c h r B : ℝ) : Prop :=
  ∀ {n : ℕ} {I : Instance n} {w : Selector n} (s : Schedule I w c),
    ∃ t, 0 ≤ t ∧ s.clock t = c * h ∧ c ≤ r * s.live t ∧ t ≤ B

variable {c h k r u B : ℝ}

theorem Knot.basic (hh : h ≤ 1) (hr : 0 ≤ r) (hbound : c ≤ r * (1 - c + c * h)) :
    Knot c h r := by
  intro n I w s t ht hk
  have hl := s.clock_le_paid ht (hk.le.trans (mul_le_of_le_one_right s.scale.1 hh))
  rw [s.balance ht]
  exact hbound.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hk.ge.trans hl)) hr)

theorem Knot.of_grid {H D : ℝ} {M : ℕ} {g : ℕ → ℝ}
    (hc : 0 < c) (hc8 : c ≤ 4 / 5) (hh : 0 < h) (hl : h ≤ H) (hu : H ≤ 1)
    (hg : Interpolation.Grid (cubic c H) h H (alpha c H) D M g)
    (hr : 0 ≤ r) (hbound : c ≤ r * (1 - c + c * g M)) : Knot c h r := by
  intro n I w s t ht hk
  obtain ⟨f, hf, he⟩ := hg.cubic_potential hc s.scale.2 hh.le ⟨hh.le.trans hl, hu⟩
  have hp := s.progress_ge hc hc8 ht hh hk hl hu hf
  rw [he] at hp
  rw [s.live_progress hc ht]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hc.le)) hr)

theorem Budget.start (hu : Knot c 0 r) : Budget c 0 r 0 := by
  intro n I w s
  have he : s.clock 0 = c * 0 := by rw [s.clock_zero, mul_zero]
  exact ⟨0, le_rfl, he, hu s 0 le_rfl he, le_rfl⟩

/-- Accumulate certified costs with the endpoint trapezoid inequality. -/
theorem Budget.step (hc : 0 < c) (hh : 0 ≤ h) (hk : h ≤ k)
    (hb : Budget c h r B) (hu : Knot c k u) :
    Budget c k u (B + (k - h) * (r + u) / 2) := by
  intro n I w s
  obtain ⟨l, hl, hel, hrl, hbl⟩ := hb s
  obtain ⟨t, ht, het⟩ := s.reaches k (hh.trans hk)
  have hut := hu s t ht het
  have hlt : l ≤ t := by
    apply (s.clock_strict.le_iff_le hl ht).mp
    rw [hel, het]
    exact mul_le_mul_of_nonneg_left hk hc.le
  refine ⟨t, ht, het, hut, ?_⟩
  have he := s.trapezoid hl hlt
  rw [hel, het] at he
  have h1 := (div_le_iff₀ (s.live_pos hl)).mpr hrl
  have h2 := (div_le_iff₀ (s.live_pos ht)).mpr hut
  rw [div_eq_mul_inv] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sub_nonneg.mpr hk)
  linarith only [he, h3, hbl]

theorem Budget.finish (hc : c ∈ Set.Ico (0 : ℝ) 1) (hb : Budget c 1 r B) (hB : B ≤ 1)
    {n : ℕ} (hn : 0 < n) (I : Instance n) : c * prophet I ≤ online I := by
  refine of_clock hn hc fun w s ↦ ?_
  obtain ⟨t, ht, he, _, hu⟩ := hb s
  rw [mul_one] at he
  exact he.ge.trans (s.clock_strict.monotoneOn ht zero_le_one (hu.trans hB))

end Clock

end ProphetSeparation
