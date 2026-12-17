module

public import ProphetSeparation.Calibration.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost of the interval between crossings

Bound the price primitive between the nominal and actual crossings
by a linear function, retaining the sign of the centering term.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice.Shift

open Set

open intervalIntegral

variable {C : ℝ → ℝ} {u e S R lo hi : ℝ}
variable {s t : Slice} {x y : ℝ}

variable (H : Shift s t)
include H

theorem extra_lower (hc : Continuous C) (hlo : ∀ z ∈ Icc s.L t.L, lo ≤ C z) :
    s.eta t * lo ≤ s.extra t C := by
  rw [extra, areaTo_sub hc]
  have h : (∫ _ in s.L..t.L, lo) ≤ ∫ z in s.L..t.L, C z :=
    integral_mono_on H.order intervalIntegrable_const (hc.intervalIntegrable _ _) hlo
  rwa [integral_const, smul_eq_mul] at h

omit H in
theorem tail_upper (hc : Continuous C) (hhi : ∀ z ∈ Icc s.L t.L, C z ≤ hi)
    (hx : x ∈ Icc s.L t.L) : -s.tail C x ≤ hi * (x - s.L) := by
  rw [tail, neg_sub, areaTo_sub hc]
  have h : (∫ z in s.L..x, C z) ≤ ∫ _ in s.L..x, hi :=
    integral_mono_on hx.1 (hc.intervalIntegrable _ _) intervalIntegrable_const
      fun z hz ↦ hhi z ⟨hz.1, hz.2.trans hx.2⟩
  rwa [integral_const, smul_eq_mul, mul_comm] at h

theorem boundary_point (h : s.Offsets C u e) (hhi : ∀ z ∈ Icc s.L t.L, C z ≤ hi)
    (hx : x ∈ Icc s.L t.L) (hr : t.h x ≤ R) :
    -s.centered t C u e x ≤ e + (R - 1) * max e 0 + R ^ 2 * (u + hi * (x - s.L)) := by
  have ha := H.act.one_le hx.2
  have he : (t.h x - 1) * e ≤ (R - 1) * max e 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ha)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hr _) (le_max_right _ _))
  have hi₀ := (h.nonneg s.L ⟨H.nom.time.1.le, H.nom.time.2⟩).trans (hhi s.L ⟨le_rfl, H.order⟩)
  have hb := mul_le_mul_of_nonneg_left (tail_upper h.cont hhi hx) (sq_nonneg (t.h x))
  have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (H.act.h_pos _).le hr 2)
    (add_nonneg h.credit (mul_nonneg hi₀ (sub_nonneg.mpr hx.1)))
  unfold centered net
  linarith only [he, hb, hc]

theorem boundary (h : s.Offsets C u e) (hhi : ∀ z ∈ Icc s.L t.L, C z ≤ hi)
    (hR : ∀ z ∈ Icc s.L t.L, t.h z ≤ R) (hs : s.eta t ≤ S) :
    -(∫ z in s.L..t.L, s.centered t C u e z) ≤
      s.eta t * (e + (R - 1) * max e 0 + R ^ 2 * (u + S * hi / 2)) := by
  have hf : Continuous (fun z : ℝ ↦ u + hi * (z - s.L)) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have ha : (∫ z in s.L..t.L, -s.centered t C u e z) ≤
      ∫ z in s.L..t.L, e + (R - 1) * max e 0 + R ^ 2 * (u + hi * (z - s.L)) :=
    integral_mono_on H.order ((centered_cont s H.act h.cont u e).neg.intervalIntegrable _ _)
      ((continuous_const.add (continuous_const.mul hf)).intervalIntegrable _ _)
      fun z hz ↦ H.boundary_point h hhi hz (hR z hz)
  have ht : (∫ z in s.L..t.L, z) = t.L ^ 2 / 2 - s.L ^ 2 / 2 := by
    rw [← areaTo_id, ← areaTo_id, areaTo_sub continuous_id]
    rfl
  have hj : Continuous (fun z : ℝ ↦ z - s.L) := continuous_id.sub continuous_const
  rw [integral_neg, integral_add intervalIntegrable_const
    ((hf.intervalIntegrable _ _).const_mul _), integral_const_mul,
    integral_add intervalIntegrable_const ((hj.intervalIntegrable _ _).const_mul _),
    integral_const_mul, integral_sub (f := fun z ↦ z)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const, ht,
    integral_const, integral_const, integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul] at ha
  have hi₀ := (h.nonneg s.L ⟨H.nom.time.1.le, H.nom.time.2⟩).trans (hhi s.L ⟨le_rfl, H.order⟩)
  have he := mul_le_mul_of_nonneg_left hs (mul_nonneg H.eta_nonneg (mul_nonneg (sq_nonneg R) hi₀))
  unfold eta at *
  linarith only [ha, he]

variable {r f b d E : ℝ}

theorem square_bound (h : s.Offsets C u e) (hr : s.rho t ≤ r)
    (hb : s.h 0 ≤ b) (hrb : r * b < 1) (hf : 1 / (1 - r * b) ≤ f)
    (hE : max e 0 ≤ E) :
    (∫ z in (0 : ℝ)..s.L, s.Y t z ^ 2 * s.adverse t C u e z) ≤
      s.eta t * (s.c * r * (s.K * allowance f b u E)) := by
  have hf₀ : 0 ≤ f := (div_nonneg zero_le_one (sub_nonneg.mpr hrb.le)).trans hf
  have ht (z : ℝ) (hz : z ∈ Icc (0 : ℝ) s.L) : t.h z ≤ f * s.h z :=
    (H.common_h_le hr hb hrb hz).trans (mul_le_mul_of_nonneg_right hf (H.nom.h_pos _).le)
  have hK : 0 ≤ s.K := integral_nonneg H.nom.time.1.le fun _ _ ↦
    pow_nonneg (H.nom.h_pos _).le 3
  have ha : 0 ≤ allowance f b u E := by
    have := (H.nom.h_pos _).trans_le hb
    have := h.credit
    have := (le_max_right e 0).trans hE
    unfold allowance
    positivity
  refine (H.square_cost h hf₀ hb hE ht).trans ?_
  have hj := mul_le_mul_of_nonneg_right
    (mul_le_mul H.rho_le hr H.rho_nonneg (mul_nonneg H.nom.c_nonneg H.eta_nonneg))
    (mul_nonneg hK ha)
  linarith only [hj]

/-- A sufficient numerical condition to absorb all terms other than the linear fee. -/
theorem linear_bound (h : s.Offsets C u e)
    (hr : s.rho t ≤ r) (hr' : r < 1) (hR : 1 / (1 - r) ≤ R)
    (hb : s.h 0 ≤ b) (hrb : r * b < 1) (hf : 1 / (1 - r * b) ≤ f)
    (hE : max e 0 ≤ E) (hd : d ≤ s.p * (720 / 1000)) (hs : s.eta t ≤ S)
    (hlo : ∀ z ∈ Icc s.L t.L, lo ≤ C z) (hhi : ∀ z ∈ Icc s.L t.L, C z ≤ hi)
    (htest : e + d * s.J * e + (R - 1) * max e 0 +
        s.c * r * (s.K * allowance f b u E) ≤
      2 * d * (s.N C - u * s.K) + s.credit t * lo - R ^ 2 * (u + S * hi / 2)) :
    t.price C s.c ≤ s.Q C + t.beta s.c * s.linear t C u e := by
  have ha := H.square_bound h hr hb hrb hf hE
  have ht := H.boundary h hhi (fun _ hz ↦ (H.tail_h_le hr hr' hz.1).trans hR) hs
  have he := mul_le_mul_of_nonneg_left (H.extra_lower h.cont hlo) H.credit_nonneg
  have hp := mul_le_mul_of_nonpos_right
    ((mul_le_mul_of_nonneg_right hd H.eta_nonneg).trans H.rho_lower) (sub_nonpos.mpr h.center)
  have hu := mul_le_mul_of_nonneg_left htest H.eta_nonneg
  have hl : s.difference t C u e - s.credit t * s.extra t C ≤ s.linear t C u e := by
    rw [H.expansion h]
    linarith only [ha, ht, he, hp, hu]
  have hi' := (H.price_center h).trans (mul_le_mul_of_nonneg_left hl
    (H.act.beta_pos H.nom.c_nonneg).le)
  linarith only [hi']

end ProphetSeparation.Calibration.Slice.Shift
