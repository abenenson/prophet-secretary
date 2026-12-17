module

public import ProphetSeparation.WidthBarrier.Existence.Geometry
public import ProphetSeparation.WidthBarrier.Existence.Optimizer
import ProphetSeparation.WidthBarrier.Existence.Slopes
import ProphetSeparation.SignCert.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The stream and pending crossings at the lowest price

Below the lowest price both gain terms are affine. The resulting formulas
determine the pending price at its crossing and the stream crossing capped
at one, including when the stream never reaches this price.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Real Set MeasureTheory intervalIntegral
open SignCert (E F D L z T M)

namespace Crossing
variable {P A B x y v : ℝ}

private theorem strictF (hp : 0 < P) : StrictMono (F P) := by
  intro x y h
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [SignCert.mass_F, SignCert.mass_F]
  exact sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left h hp))) _

private theorem reflected (P x : ℝ) :
    (∫ t in (0:ℝ)..x, F P (x-t)) = T P 0 x := by
  rw [integral_comp_sub_left, sub_self, sub_zero]
  rfl

private theorem scaled (P x : ℝ) :
    T P 0 x = x^2 * (SignCert.phi 0 (P*x) - SignCert.phi 1 (P*x)) := by
  rw [SignCert.T_scale]; ring

/-- Both orders of the two crossings give the same bottom price. -/
theorem at_pending (hp : 0 < P) (hb : 0 < B)
    (h : B * v = B * F P B + E P B * ∫ t in (0:ℝ)..min A B, F P (A-t)) :
    v = SignCert.v P A B := by
  apply mul_left_cancel₀ hb.ne'
  rw [h, SignCert.v, z]
  rcases le_total A B with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, reflected, scaled]
    field_simp
  · have he (t : ℝ) : F P (A-t) = F P (A-B) + E P (A-B)*F P (B-t) := by
      rw [show A-t = (A-B)+(B-t) by ring, SignCert.F_add P (A-B) hp]
    have ha := SignCert.F_add P B hp (A-B)
    rw [show B+(A-B) = A by ring] at ha
    have hb' : E P A = E P B * E P (A-B) := by
      unfold E; rw [← exp_add]; congr 1; ring
    have hi : IntervalIntegrable (fun t ↦ F P (B-t)) volume 0 B := ((SignCert.cont_M P 0).comp (continuous_const.sub continuous_id' :
      Continuous (fun t : ℝ ↦ B-t))).intervalIntegrable (0:ℝ) B (μ := volume)
    rw [min_eq_right hle, max_eq_left hle]
    rw [show (fun t ↦ F P (A-t)) = _ from funext he]
    rw [integral_add intervalIntegrable_const (hi.const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, reflected, scaled, smul_eq_mul, ha, hb']
    field_simp
    ring

private theorem offset (hp : 0 < P) {w : ℝ} (hw : P*w < 1) :
    F P (w * L (P*w)) = w := by
  apply mul_left_cancel₀ hp.ne'
  rw [SignCert.mass_F, E, ← mul_assoc, L]
  split
  next hz => simp [hz]
  next hz =>
    rw [mul_div_cancel₀ _ hz, neg_neg, exp_log (sub_pos.mpr hw)]
    ring

/-- Test the unrestricted crossing only below the end of the horizon. -/
theorem before_D (d : SignCert.Domain P A B) (hx : x < 1) :
    F P x < SignCert.v P A B ↔ x < D P A B := by
  have hp := d.mass.1
  have hz := offset hp (lt_of_le_of_lt d.z_bounds.2 (by norm_num : (3:ℝ)/4 < 1))
  have he := SignCert.F_add P (max A B) hp (z P A B * L (P*z P A B))
  rw [hz] at he
  rw [SignCert.v, ← he, (strictF hp).lt_iff_lt, D]
  simp only [← sub_lt_iff_lt_add', lt_min_iff]
  exact (and_iff_right (show x - max A B < 1 - max A B by linarith)).symm


/-- Integrating factor for both trajectories on a price band. -/
private theorem linear {f k : ℝ → ℝ} {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1)
    (hf : f 0 = 0) (hk : Continuous k)
    (hd : ∀ t ∈ Icc (0:ℝ) h,
      HasDerivWithinAt f (k t - P * f t) (Icc 0 1) t) :
    f h = E P h * ∫ t in (0:ℝ)..h, exp (P*t) * k t := by
  let g := fun t ↦ exp (P*t) * f t
  have hg (t) (ht : t ∈ Icc (0:ℝ) h) :
      HasDerivWithinAt g (exp (P*t) * k t) (Icc 0 1) t := by
    have hp := ((hasDerivAt_id' t).const_mul P).exp.hasDerivWithinAt (s := Icc 0 1)
    convert hp.mul (hd t ht) using 1
    ring
  have hc : ContinuousOn g (Icc 0 h) := fun t ht ↦
    (hg t ht).continuousWithinAt.mono (Icc_subset_Icc_right hh.2)
  have hkc : Continuous (fun t ↦ exp (P*t) * k t) :=
    (continuous_const.mul continuous_id').rexp.mul hk
  rw [integral_eq_sub_of_hasDerivAt_of_le hh.1 hc
    (fun t ht ↦ (hg t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hh.2))) (hkc.intervalIntegrable _ _)]
  simp only [g, hf, mul_zero, sub_zero, E, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

variable (g : RunningGame) (hnorm : streamGain g 0 = 1)
include hnorm in

private theorem affine (hmarks : ∀ᵐ c ∂g.Λ, v < c) (hx : x ≤ v) :
    streamGain g x = 1 - g.rate * x := by
  have he : g.response 1 x = g.firstMoment := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hmarks] with c hc
    simp [max_eq_left (hx.trans hc.le)]
  rw [gain_response, he, ← gain_zero, hnorm]

private theorem derivF (P x : ℝ) : HasDerivAt (F P) (1 - P * F P x) x := by
  rw [SignCert.mass_F, sub_sub_cancel]
  simpa only [F, pow_zero, one_mul] using SignCert.deriv_M P x 0

include hnorm in
theorem alone (hmarks : ∀ᵐ c ∂g.Λ, v < c) (hx : x ∈ Icc (0:ℝ) 1)
    (hv : g.X x ≤ v) : g.X x = F g.rate x := by
  have hz : g.X 0 - F g.rate 0 = 0 := by simp [g.X_zero, F, M]
  have h := linear (P := g.rate) (f := fun t ↦ g.X t - F g.rate t)
    (k := fun _ ↦ 0) hx hz continuous_const
  apply sub_eq_zero.mp
  refine (h ?_).trans (by simp)
  intro t ht
  have ht' := Icc_subset_Icc_right hx.2 ht
  have e := (X_gain_deriv g ht').sub (derivF g.rate t).hasDerivWithinAt
  rw [affine g hnorm hmarks ((g.X_mono ht' hx ht.2).trans hv)] at e
  convert e using 1
  ring

variable (o : Optimum)

private theorem stream (d : SignCert.Domain o.g.rate o.A B)
    (hmarks : ∀ᵐ c ∂o.g.Λ, v < c) (hv : 0 ≤ v) (he : v = SignCert.v o.g.rate o.A B) :
    (∀ h ∈ Ico (0:ℝ) 1, o.g.X h < v ↔ h < D o.g.rate o.A B) ∧
    (∀ h ∈ Icc (0:ℝ) (D o.g.rate o.A B), o.g.X h = F o.g.rate h) := by
  let b := D o.g.rate o.A B
  have hb : b ≤ 1 := by
    unfold b D
    exact (add_le_add_right (min_le_left _ _) _).trans_eq (add_sub_cancel ..)
  have hle (t) (ht : t ∈ Icc (0:ℝ) b) : o.g.X t ≤ v := by
    by_contra! h
    have ht' := ht.2.trans hb
    obtain ⟨u,hu,huv⟩ := intermediate_value_Ico ht.1
      (o.g.alone_equation.2.mono (Icc_subset_Icc_right ht'))
      (show v ∈ Ico (o.g.X 0) (o.g.X t) from ⟨by rw [o.g.X_zero]; exact hv,h⟩)
    have hu' := hu.2.trans_le ht'
    have hlt := (before_D d hu').mpr (hu.2.trans_le ht.2)
    rw [← alone o.g o.norm hmarks ⟨hu.1,hu'.le⟩ huv.le, huv, ← he] at hlt
    exact (lt_irrefl _ hlt)
  have ha (t) (ht : t ∈ Icc (0:ℝ) b) :=
    alone o.g o.norm hmarks ⟨ht.1, ht.2.trans hb⟩ (hle t ht)
  refine ⟨fun t ht ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ha⟩
  · apply (before_D d ht.2).mp
    rwa [← alone o.g o.norm hmarks (Ico_subset_Icc_self ht) h.le, ← he]
  · rw [ha t ⟨ht.1,h.le⟩, he]
    exact (before_D d ht.2).mpr h

private theorem correction (hp : 0 < P) (ha : 0 ≤ A) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, exp (P*t) * (max (F P A) (F P t) - F P t)) =
      ∫ t in (0:ℝ)..min A x, F P (A-t) := by
  let f := fun t ↦ exp (P*t) * (max (F P A) (F P t) - F P t)
  have hc : Continuous (F P) := SignCert.cont_M P 0
  have hf : Continuous f :=
    (continuous_const.mul continuous_id').rexp.mul ((continuous_const.sup hc).sub hc)
  have hi : (∫ t in (0:ℝ)..min A x, f t) = ∫ t in (0:ℝ)..min A x, F P (A-t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (le_min ha hx)]
    intro t ht
    have ht' := ht.2.trans (min_le_left _ _)
    have he := SignCert.F_add P t hp (A-t)
    rw [add_sub_cancel] at he
    change exp (P*t) * (max (F P A) (F P t) - F P t) = F P (A-t)
    rw [max_eq_left ((strictF hp).monotone ht'), he, add_sub_cancel_left, ← mul_assoc, E,
      ← exp_add, add_neg_cancel, exp_zero, one_mul]
  change (∫ t in (0:ℝ)..x, f t) = _
  rw [← hi]
  rcases le_total x A with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h, ← integral_add_adjacent_intervals (hf.intervalIntegrable 0 A)
    (hf.intervalIntegrable A x), add_eq_left]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) ?_).trans (by simp)
  rw [uIcc_of_le h]
  intro t ht
  simp only [f, max_eq_right ((strictF hp).monotone ht.1), sub_self, mul_zero]

private theorem pending (hmarks : ∀ᵐ c ∂o.g.Λ, v < c) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : o.g.Y x ≤ v) :
    x*o.g.Y x = x*F o.g.rate x + E o.g.rate x *
      ∫ t in (0:ℝ)..min o.A x, F o.g.rate (o.A-t) := by
  let P := o.g.rate
  let k := fun t ↦ max (F P o.A) (F P t) - F P t
  let f := fun t ↦ o.g.weighted t - t*F P t
  have hf : f 0 = 0 := by simp [f, o.g.weighted_zero]
  have hc : Continuous (F P) := SignCert.cont_M P 0
  have hk : Continuous k := (continuous_const.sup hc).sub hc
  have h := linear (P := P) hx hf hk
  rw [← correction o.mass.1 o.sure.1.le hx.1, ← sub_eq_iff_eq_add', mul_comm x (o.g.Y x),
    ← weighted_all _ hx]
  apply h
  intro t ht
  have ht' := Icc_subset_Icc_right hx.2 ht
  have hy' := (o.g.Y_mono ht' hx ht.2).trans hy
  have e := (weighted_gain_deriv o.g ht').sub
    (((hasDerivAt_id' t).mul (derivF P t)).hasDerivWithinAt)
  rw [affine o.g o.norm hmarks hy', alone o.g o.norm hmarks ht' ((X_le_Y o.g ht').trans hy'), o.price] at e
  convert e using 1
  dsimp only [k, f, P]
  rw [weighted_all _ ht']
  ring

end Crossing

/-- Solve for the bottom price and both crossings, including a stream
trajectory that remains strictly below this price at the horizon. -/
theorem Optimum.crossings (o : Optimum) {v B : ℝ}
    (hv : o.g.a < v) (hmarks : ∀ᵐ c ∂o.g.Λ, v < c)
    (hB : B ∈ Ioc (0:ℝ) 1) (hy : o.g.Y B = v) :
    v = SignCert.v o.g.rate o.A B ∧
    (∀ h ∈ Ico (0:ℝ) 1, o.g.X h < v ↔ h < SignCert.D o.g.rate o.A B) ∧
    (∀ h ∈ Icc (0:ℝ) (SignCert.D o.g.rate o.A B), o.g.X h = SignCert.F o.g.rate h) ∧
    (∀ h ∈ Ico (0:ℝ) 1, o.g.Y h < v ↔ h < B) ∧
    ∀ h ∈ Icc (0:ℝ) B, h*o.g.Y h = h*SignCert.F o.g.rate h + SignCert.E o.g.rate h *
      ∫ x in (0:ℝ)..min o.A h, SignCert.F o.g.rate (o.A-x) := by
  have d : SignCert.Domain o.g.rate o.A B :=
    ⟨o.mass,o.sure,hB,o.upper,o.lower⟩
  have hc (t) (ht : t ∈ Icc (0:ℝ) B) :=
    Crossing.pending o hmarks (Icc_subset_Icc_right hB.2 ht)
      ((o.g.Y_mono (Icc_subset_Icc_right hB.2 ht) ⟨hB.1.le,hB.2⟩ ht.2).trans_eq hy)
  have eqn := hc B (right_mem_Icc.mpr hB.1.le)
  rw [hy] at eqn
  have he := Crossing.at_pending o.mass.1 hB.1 eqn
  obtain ⟨h₁,h₂⟩ := Crossing.stream o d hmarks (o.g.price.trans hv.le) he
  refine ⟨he,h₁,h₂,fun t ht ↦ ?_,hc⟩
  rw [← hy]
  refine ⟨fun h ↦ lt_of_not_ge fun hn ↦ h.not_ge
    (o.g.Y_mono ⟨hB.1.le,hB.2⟩ (Ico_subset_Icc_self ht) hn), fun h ↦ ?_⟩
  exact sub_pos.mp ((mul_pos (commonSlope_pos o.g o.drift_pos) (sub_pos.mpr h)).trans_le
    ((lowerSlopes o.g).2 t B ht.1 h.le hB.2))

end ProphetSeparation.WidthBarrier
