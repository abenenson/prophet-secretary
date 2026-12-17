module

public import ProphetSeparation.Calibration.Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single crossing and the comparison second moment

For a positive decreasing log-convex function ending at one, any excess
over the matched exponential precedes any shortfall. The decreasing sum
of the two curves separates the positive and negative parts.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Moment

open Set Quadratic Shape intervalIntegral

/-- Normalized inverse survival in score coordinates. -/
structure Envelope (h : ℝ → ℝ) : Prop where
  cont : ContinuousOn h (Icc 0 1)
  pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < h x
  anti : AntitoneOn h (Icc 0 1)
  terminal : h 1 = 1
  convex : ConvexOn ℝ (Icc 0 1) (fun x ↦ Real.log (h x))

variable {h : ℝ → ℝ} {k x y : ℝ}

theorem Envelope.chord (H : Envelope h) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    (1 - y) * Real.log (h x) ≤ (1 - x) * Real.log (h y) := by
  rcases hyx.eq_or_lt with rfl | hyx
  · exact le_rfl
  rcases hx.eq_or_lt with rfl | hx
  · simp [H.terminal]
  simpa [H.terminal] using H.convex.secant_mono_aux1 ⟨hy, hyx.le.trans hx.le⟩
    (right_mem_Icc.mpr zero_le_one) hyx hx

theorem Envelope.order (H : Envelope h) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (ha : model k x < h x) (hb : h y < model k y) : x ≤ y := by
  by_contra! hyx
  have ht := Real.log_lt_log (Real.exp_pos _) ha
  have hu := Real.log_lt_log (H.pos y hy) hb
  simp only [model, Real.log_exp] at ht hu
  have hl := mul_lt_mul_of_pos_left ht (by linarith only [hyx, hx.2] : 0 < 1 - y)
  linarith only [hl, mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr hx.2),
    H.chord hy.1 hyx.le hx.2]

theorem Envelope.separate (H : Envelope h) (hk : 0 ≤ k) :
    ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      model k x ^ 2 - c * model k x ≤ h x ^ 2 - c * h x := by
  let A := insert (0 : ℝ) {v | ∃ y ∈ Icc (0 : ℝ) 1, h y < model k y ∧
    v = h y + model k y}
  have hb : BddAbove A := by
    refine ⟨h 0 + model k 0, ?_⟩
    rintro v (rfl | ⟨y, hy, _, rfl⟩)
    · exact add_nonneg (H.pos _ (left_mem_Icc.mpr zero_le_one)).le (Real.exp_pos _).le
    exact add_le_add (H.anti (left_mem_Icc.mpr zero_le_one) hy hy.1) (model_anti hk hy.1)
  refine ⟨sSup A, fun x hx ↦ ?_⟩
  rcases lt_trichotomy (h x) (model k x) with ha | ha | ha
  · have hs := le_csSup hb (show h x + model k x ∈ A from Or.inr ⟨x, hx, ha, rfl⟩)
    linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha.le)]
  · rw [ha]
  · have hs : sSup A ≤ h x + model k x := by
      refine csSup_le ⟨0, Or.inl rfl⟩ ?_
      rintro v (rfl | ⟨y, hy, h', rfl⟩)
      · exact add_nonneg (H.pos _ hx).le (Real.exp_pos _).le
      have ho := H.order hx hy ha h'
      exact add_le_add (H.anti hx hy ho) (model_anti hk ho)
    linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha.le)]

theorem mean_shift (c : ℝ) (hc : ContinuousOn h (Icc 0 1)) :
    mean (fun x ↦ h x ^ 2 - c * h x) = mean (fun x ↦ h x ^ 2) - c * mean h := by
  unfold mean
  rw [integral_sub (f := fun x ↦ h x ^ 2) (g := fun x ↦ c * h x) (int_on (hc.pow 2) le_rfl zero_le_one le_rfl)
    (int_on (continuousOn_const.mul hc) le_rfl zero_le_one le_rfl), integral_const_mul]

theorem Envelope.moment_le (H : Envelope h) (hk : 0 ≤ k)
    (he : k * mean h = Real.exp k - 1) (hz : k = 0 → mean h = 1) :
    reference (mean h) k ≤ mean (fun x ↦ h x ^ 2) := by
  obtain ⟨c, hc⟩ := H.separate hk
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :=
    int_on ((hf.pow 2).sub (continuousOn_const (c := c) |>.mul hf)) le_rfl zero_le_one le_rfl
  have hm := (model_cont k).continuousOn (s := Icc 0 1)
  have hle := integral_mono_on zero_le_one (hint hm) (hint H.cont) hc
  change mean (fun x ↦ model k x ^ 2 - c * model k x) ≤
    mean (fun x ↦ h x ^ 2 - c * h x) at hle
  rw [mean_shift c hm, mean_shift c H.cont, model_integral he hz, model_square he hz] at hle
  exact (sub_le_sub_iff_right _).mp hle

theorem mean_const (c : ℝ) : mean (fun _ ↦ c) = c := by simp [mean]

theorem mean_mono {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) : mean f ≤ mean g :=
  integral_mono_on zero_le_one (int_on hf le_rfl zero_le_one le_rfl)
    (int_on hg le_rfl zero_le_one le_rfl) hfg

theorem Envelope.variance (H : Envelope h) : mean h ^ 2 ≤ mean (fun x ↦ h x ^ 2) := by
  have hv : mean (fun _ ↦ -(mean h ^ 2)) ≤ mean (fun x ↦ h x ^ 2 - 2 * mean h * h x) :=
    mean_mono continuousOn_const ((H.cont.pow 2).sub (continuousOn_const.mul H.cont))
      fun x _ ↦ by linarith only [sq_nonneg (h x - mean h)]
  rw [mean_const, mean_shift _ H.cont] at hv
  linarith only [hv]

theorem Envelope.one_le (H : Envelope h) : 1 ≤ mean h :=
  (mean_const 1).symm.trans_le (mean_mono continuousOn_const H.cont fun _ hx ↦
    H.terminal ▸ H.anti hx (right_mem_Icc.mpr zero_le_one) hx.2)

end ProphetSeparation.Calibration.Moment
