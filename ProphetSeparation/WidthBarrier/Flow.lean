module

public import ProphetSeparation.WidthBarrier.Thresholds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Integral equations for the survival calculation

The reference rule is compared directly to the fixed-point curves. Its
pending potential includes the length of the remaining interval. This
avoids dividing the differential equation by the remaining time.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.RunningGame
open MeasureTheory Set

variable (g : RunningGame)

/-- Drift plus the value above a specified continuation. -/
def growth (v : ℝ) := g.d + g.response 1 v - g.rate*v


theorem growth_eq (v : ℝ) :
    g.growth v = g.d + ∫ c, (c-v) * (if v < c then 1 else 0) ∂g.Λ := by
  have he : (∫ _ : ℝ, v ∂g.Λ) = g.rate*v := by rw [integral_const, smul_eq_mul]; rfl
  rw [growth,← he, add_sub_assoc, response, ← integral_sub (g.response_integrable 1 v)
    (integrable_const _)]
  congr 1
  exact integral_congr_ae <| ae_of_all _ fun c ↦ by
    rcases lt_or_ge v c with h|h
    · simp [h,max_eq_left h.le]
    simp [h.not_gt,max_eq_right h]

theorem growth_continuous : Continuous g.growth :=
  (continuous_const.add (g.response_continuous continuous_const continuous_id')).sub
    (continuous_const.mul continuous_id')

/-- The pending equation includes the option to take the sure price. -/
def pendingGrowth (h : ℝ) := max g.a (g.X h) + h * g.growth (g.Y h)

theorem pendingGrowth_continuous : ContinuousOn g.pendingGrowth (Icc 0 1) :=
  (continuousOn_const.sup g.alone_equation.2).add
    (continuousOn_id.mul (g.growth_continuous.comp_continuousOn g.Y_continuous))

theorem weighted_growth {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt g.weighted (g.pendingGrowth h) (Icc 0 1) h := by
  have hw : g.weighted h = g.Y h * h := by
    rcases hh.1.eq_or_lt with he | he
    · rw [← he,g.weighted_zero,mul_zero]
    exact g.weighted_eq he
  have he : g.pendingFlow h - g.rate*g.weighted h = g.pendingGrowth h := by
    rw [pendingFlow,hw,g.scale_response hh.1,pendingGrowth,growth]
    ring
  rw [← he]
  exact g.weighted_deriv hh

private lemma primitive {f r : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hr : ContinuousOn r (Icc 0 1)) (hz : f 0 = 0)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (r x) (Icc 0 1) x)
    {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..h, r x) = f h := by
  have hs : Icc 0 h ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hh.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.1 (hf.mono hs) _
    ((hr.mono hs).intervalIntegrable_of_Icc hh.1), hz, sub_zero]
  intro x hx
  exact (hd x (hs (Ioo_subset_Icc_self hx))).hasDerivAt
    (Icc_mem_nhds hx.1 (hx.2.trans_le hh.2))

theorem X_integral {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..h, g.growth (g.X x)) = g.X h :=
  primitive g.alone_equation.2 (g.growth_continuous.comp_continuousOn g.alone_equation.2)
    g.X_zero (fun _ hx ↦ g.X_deriv hx) hh

theorem weighted_integral {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..h, g.pendingGrowth x) = g.weighted h :=
  primitive g.pending_equation.2 g.pendingGrowth_continuous g.weighted_zero
    (fun _ hx ↦ g.weighted_growth hx) hh

private lemma reverse_ac {r f : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 1))
    (he : ∀ h ∈ Icc (0:ℝ) 1, (∫ x in (0:ℝ)..h, r x) = f h)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    AbsolutelyContinuousOnInterval (fun u ↦ f (1-u)) t 1 := by
  have hsub : MapsTo (fun x ↦ 1-x) (Icc t 1) (Icc (0:ℝ) 1) :=
    fun _ hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self _ (ht.1.trans hx.1)⟩
  have hi : IntervalIntegrable (fun u ↦ r (1-u)) volume t 1 :=
    (hr.comp (continuousOn_const.sub continuousOn_id) hsub).intervalIntegrable_of_Icc ht.2
  refine ((hi.absolutelyContinuousOnInterval_intervalIntegral (right_mem_uIcc)).const_mul
    (-1)).congr ?_
  intro u hu
  rw [uIcc_of_le ht.2] at hu
  change -1 * (∫ x in (1:ℝ)..u, r (1-x)) = f (1-u)
  rw [neg_one_mul, ← intervalIntegral.integral_symm,
    intervalIntegral.integral_comp_sub_left, sub_self, he _ (hsub hu)]

theorem X_reverse_ac {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    AbsolutelyContinuousOnInterval (fun u ↦ g.X (1-u)) t 1 :=
  reverse_ac (g.growth_continuous.comp_continuousOn g.alone_equation.2)
    (fun _ hh ↦ g.X_integral hh) ht

theorem weighted_reverse_ac {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    AbsolutelyContinuousOnInterval (fun u ↦ g.weighted (1-u)) t 1 :=
  reverse_ac g.pendingGrowth_continuous (fun _ hh ↦ g.weighted_integral hh) ht

section Balance

variable {t : ℝ} {P H r : ℝ → ℝ}

/-- Survival times the post-sure continuation. -/
theorem post_product_ac (ht : t ∈ Icc (0:ℝ) 1) (hp : AbsolutelyContinuousOnInterval P t 1) :
    AbsolutelyContinuousOnInterval (fun u ↦ P u * g.X (1-u)) t 1 :=
  hp.fun_mul (g.X_reverse_ac ht)

/-- Survival times the pending continuation and remaining length. -/
theorem pre_product_ac (ht : t ∈ Icc (0:ℝ) 1) (hp : AbsolutelyContinuousOnInterval P t 1) :
    AbsolutelyContinuousOnInterval (fun u ↦ P u * ((1-u) * g.Y (1-u))) t 1 := by
  refine (hp.fun_mul (g.weighted_reverse_ac ht)).congr ?_
  intro u hu
  rw [uIcc_of_le ht.2] at hu
  dsimp
  rcases hu.2.eq_or_lt with e|e
  · simp [e,g.weighted_zero]
  rw [g.weighted_eq (sub_pos.mpr e),mul_comm (1-u)]

private lemma telescope {f a b : ℝ → ℝ} (ht : t ≤ 1)
    (hf : AbsolutelyContinuousOnInterval f t 1) (hz : f 1 = 0)
    (hi : IntervalIntegrable a volume t 1)
    (hd : ∀ᵐ u : ℝ, u ∈ Ioo t 1 → HasDerivAt f (b u - a u) u) :
    (∫ u in t..1, a u) = f t + ∫ u in t..1, b u := by
  have he : (∫ u in t..1, b u) = ∫ u in t..1, a u + deriv f u := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd,volume.ae_ne (1:ℝ)] with u hu hne hs
    rw [uIoc_of_le ht] at hs
    rw [(hu ⟨hs.1,hs.2.lt_of_ne hne⟩).deriv]
    ring
  rw [he,intervalIntegral.integral_add hi hf.intervalIntegrable_deriv,
    hf.integral_deriv_eq_sub,hz]
  ring

private lemma reverse_deriv {f : ℝ → ℝ} {x d : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hf : HasDerivWithinAt f d (Icc 0 1) (1-x)) :
    HasDerivAt (fun u ↦ f (1-u)) (-d) x := by
  have hd := hf.hasDerivAt (Icc_mem_nhds (sub_pos.mpr hx.2) (sub_lt_self _ hx.1))
  have e := hd.comp x ((hasDerivAt_id' x).const_sub (1:ℝ))
  simp only [mul_neg, mul_one] at e
  exact e

/-- Instantaneous error, using the total conditional qualifying intensity
H and the conditional payment rate r. -/
def discrepancy (H r : ℝ → ℝ) (u v : ℝ) := r u - H u * v - g.growth v

theorem post_balance (ht : t ∈ Icc (0:ℝ) 1) (hp : AbsolutelyContinuousOnInterval P t 1)
    (hd : ∀ᵐ u : ℝ, u ∈ Ioo t 1 → HasDerivAt P (-(P u * H u)) u)
    (hi : IntervalIntegrable (fun u ↦ P u * r u) volume t 1) :
    (∫ u in t..1, P u * r u) = P t * g.X (1-t) +
      ∫ u in t..1, P u * g.discrepancy H r u (g.X (1-u)) := by
  refine telescope ht.2 (g.post_product_ac ht hp) (by simp [g.X_zero]) hi ?_
  filter_upwards [hd] with u hu hx
  have h : u ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans_lt hx.1,hx.2⟩
  have hy : 1-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h.2.le,sub_le_self _ h.1.le⟩
  convert (hu hx).mul (reverse_deriv h (g.X_deriv hy)) using 1
  unfold discrepancy growth aloneFlow
  ring


theorem pre_balance (ht : t ∈ Icc (0:ℝ) 1) (hp : AbsolutelyContinuousOnInterval P t 1)
    (hd : ∀ᵐ u : ℝ, u ∈ Ioo t 1 → HasDerivAt P (-(P u * H u)) u)
    (hi : IntervalIntegrable (fun u ↦ P u * r u) volume t 1) :
    (∫ u in t..1, (1-u)*(P u*r u) + P u*max g.a (g.X (1-u))) =
      P t*g.weighted (1-t) +
      ∫ u in t..1, (1-u)*P u*g.discrepancy H r u (g.Y (1-u)) := by
  have hs : MapsTo (fun u ↦ 1-u) (uIcc t 1) (Icc (0:ℝ) 1) := by
    rw [uIcc_of_le ht.2]
    exact fun _ hx ↦ ⟨sub_nonneg.mpr hx.2,sub_le_self _ (ht.1.trans hx.1)⟩
  have hc := g.alone_equation.2.comp (continuousOn_const.sub continuousOn_id) hs
  have hi' : IntervalIntegrable (fun u ↦ (1-u)*(P u*r u) + P u*max g.a (g.X (1-u)))
      volume t 1 := (hi.continuousOn_mul (continuousOn_const.sub continuousOn_id)).add
    (hp.continuousOn.mul (continuousOn_const.sup hc)).intervalIntegrable
  refine telescope ht.2 (hp.fun_mul (g.weighted_reverse_ac ht))
    (by simp [g.weighted_zero]) hi' ?_
  filter_upwards [hd] with u hu hx
  have h : u ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans_lt hx.1,hx.2⟩
  have hy : 1-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h.2.le,sub_le_self _ h.1.le⟩
  convert (hu hx).mul (reverse_deriv h (g.weighted_growth hy)) using 1
  unfold discrepancy pendingGrowth
  rw [g.weighted_eq (sub_pos.mpr h.2)]
  ring

end Balance

end ProphetSeparation.RunningGame
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set

/-- Averaging a pending sure date leaves a triangular weight.
This identity controls the division even on very short suffixes. -/
theorem pending_weight {t : ℝ} (ht : t < 1) :
    (∫ u in t..1, 1-u) / (1-t) = (1-t)/2 := by
  have h : 0 < 1-t := sub_pos.mpr ht
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  field_simp
  ring

theorem survival_weight {t : ℝ} (ht : t < 1) {P : ℝ → ℝ}
    (hi : IntervalIntegrable P volume t 1) (hp : ∀ u ∈ Icc t 1, P u ≤ 1) :
    (∫ u in t..1, P u * (1-u)) / (1-t) ≤ (1-t)/2 := by
  rw [← pending_weight ht]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr ht.le)
  refine intervalIntegral.integral_mono_on ht.le
    (hi.mul_continuousOn (continuousOn_const.sub continuousOn_id))
    (intervalIntegrable_const.sub (continuous_id'.intervalIntegrable _ _)) ?_
  exact fun u hu ↦ mul_le_of_le_one_left (sub_nonneg.mpr hu.2) (hp u hu)

/-- Each of the two integrated residuals costs at most K times half
the remaining time after averaging over the sure date. -/
theorem weighted_error {t K : ℝ} (ht : t < 1) {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume t 1) (h : ∀ u ∈ Icc t 1, |f u| ≤ K*(1-u)) :
    |(∫ u in t..1, f u) / (1-t)| ≤ K * ((1-t)/2) := by
  rw [abs_div,abs_of_pos (sub_pos.mpr ht),← pending_weight ht,← mul_div_assoc,
    ← intervalIntegral.integral_const_mul]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr ht.le)
  refine le_trans (intervalIntegral.abs_integral_le_integral_abs ht.le) ?_
  exact intervalIntegral.integral_mono_on ht.le hi.abs
    ((intervalIntegrable_const.sub (continuous_id'.intervalIntegrable _ _)).const_mul _) h

end ProphetSeparation.WidthBarrier
