module

public import ProphetSeparation.Calibration.Primitive
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix control for the pricing weight

The weighted running average of a tariff dominates its endpoint.
Its derivative is therefore nonpositive. A second mean value theorem
allows any nonnegative decreasing multiplier on the signed prefixes.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open intervalIntegral

/-- A price weight with the required linear prefix comparison. -/
structure Tariff (C : ℝ → ℝ) : Prop where
  cont : Continuous C
  nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ C z
  average : ∀ z ∈ Icc (0 : ℝ) 1, z ^ 2 * C z ≤ 2 * areaTo (fun t ↦ t * C t) z

variable {C : ℝ → ℝ} {L : ℝ}

theorem areaTo_id (x : ℝ) : areaTo id x = x ^ 2 / 2 := by
  have hd (z : ℝ) : HasDerivAt (fun y ↦ y ^ 2 / 2) (id z) z := by
    convert ((hasDerivAt_id' z).pow 2).div_const 2 using 1
    simp
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun z _ ↦ hd z)
    (continuous_id.intervalIntegrable _ _)
  simpa [areaTo] using h

theorem Tariff.average_anti (H : Tariff C) :
    AntitoneOn (fun z ↦ areaTo (fun t ↦ t * C t) z / z ^ 2) (Ioc (0 : ℝ) 1) := by
  let F := areaTo (fun t ↦ t * C t)
  have hc : Continuous (fun t ↦ t * C t) := continuous_id.mul H.cont
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun z ↦ F z / z ^ 2)
      ((x * C x * x ^ 2 - F x * (2 * x)) / (x ^ 2) ^ 2) x := by
    simpa using! (areaTo_deriv hc x).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero _ hx.ne')
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
  · exact fun x hx ↦ (hd x hx.1).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt
  intro x hx
  have ht : x ∈ Ioc (0 : ℝ) 1 := interior_subset hx
  rw [(hd x ht.1).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left (H.average x ⟨ht.1.le, ht.2⟩) ht.1.le
  unfold F
  linarith only [h]

theorem Tariff.fixed_prefix (H : Tariff C) (hL : L ∈ Icc (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) L) :
    0 ≤ ∫ z in (0 : ℝ)..x, z * (C z - C L) := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, integral_same]
  have hl : 0 < L := h.trans_le hx.2
  have ht := H.average_anti ⟨h, hx.2.trans hL.2⟩ ⟨hl, hL.2⟩ hx.2
  have hu : C L / 2 ≤ areaTo (fun t ↦ t * C t) L / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [H.average L hL]
  have he := (le_div_iff₀ (by positivity : 0 < x ^ 2)).mp (hu.trans ht)
  have hc : Continuous (fun t ↦ t * C t) := continuous_id.mul H.cont
  simp only [mul_sub]
  rw [integral_sub (f := fun t ↦ t * C t) (g := fun t ↦ t * C L)
    (hc.intervalIntegrable _ _) ((continuous_id.intervalIntegrable _ _).mul_const _),
    integral_mul_const]
  change 0 ≤ areaTo (fun t ↦ t * C t) x - areaTo id x * C L
  rw [areaTo_id]
  linarith only [he]

theorem prefix_weight {f g : ℝ → ℝ} (hL : 0 ≤ L) (hf : 0 ≤ f L)
    (ha : AntitoneOn f (Icc 0 L)) (hg : Continuous g)
    (hp : ∀ x ∈ Icc (0 : ℝ) L, 0 ≤ ∫ t in (0 : ℝ)..x, g t) :
    0 ≤ ∫ z in (0 : ℝ)..L, f z * g z := by
  obtain ⟨x, hx, h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hL
    hf ha (hg.intervalIntegrable _ _)
  rw [h]
  exact mul_nonneg (hf.trans (ha ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL)) (hp x hx)

theorem slope_anti {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hz : f 0 = 0) (h : ∀ x ∈ Ioc (0 : ℝ) L, x * g x ≤ f x) :
    AntitoneOn (dslope f 0) (Icc 0 L) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (dslope f 0) ((g x * x - f x) / x ^ 2) x := by
    have he := (hf x).div (hasDerivAt_id' x) hx.ne'
    rw [mul_one] at he
    apply he.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [dslope_of_ne f (show y ≠ 0 from ne_of_gt hy), slope_def_field, hz]
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact ((continuousOn_dslope (by simp : (Set.univ : Set ℝ) ∈ nhds 0)).mpr
      ⟨hc.continuousOn, (hf 0).differentiableAt⟩).mono (subset_univ _)
  · rw [interior_Icc]
    exact fun _ hx ↦ (hd _ hx.1).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  rw [(hd x hx.1).deriv, mul_comm]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h x ⟨hx.1, hx.2.le⟩)) (sq_nonneg _)

/-- Pull out the endpoint tariff against a nonnegative decreasing ratio f(z)/z. -/
theorem Tariff.multiplier (H : Tariff C) (hL : L ∈ Ioc (0 : ℝ) 1)
    {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x) (hz : f 0 = 0)
    (hl : 0 ≤ f L) (h : ∀ x ∈ Ioc (0 : ℝ) L, x * g x ≤ f x) :
    C L * (∫ z in (0 : ℝ)..L, f z) ≤ ∫ z in (0 : ℝ)..L, C z * f z := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have he : 0 ≤ dslope f 0 L := by
    rw [dslope_of_ne _ hL.1.ne', slope_def_field, hz, sub_zero, sub_zero]
    exact div_nonneg hl hL.1.le
  have ht := prefix_weight (g := fun z ↦ z * (C z - C L)) hL.1.le he
    (slope_anti hf hz h) (continuous_id.mul (H.cont.sub continuous_const))
    (fun _ hx ↦ H.fixed_prefix ⟨hL.1.le, hL.2⟩ hx)
  have eq (z : ℝ) : dslope f 0 z * (z * (C z - C L)) = C z * f z - C L * f z := by
    have hd := sub_smul_dslope f 0 z
    rw [smul_eq_mul, hz, sub_zero, sub_zero] at hd
    rw [← mul_assoc, mul_comm _ z, hd]
    ring
  simp only [eq] at ht
  rw [integral_sub (f := fun z ↦ C z * f z) (g := fun z ↦ C L * f z)
    ((H.cont.mul hc).intervalIntegrable _ _) ((hc.intervalIntegrable _ _).const_mul _),
    integral_const_mul] at ht
  exact sub_nonneg.mp ht

end ProphetSeparation.Calibration
