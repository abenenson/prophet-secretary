module

public import ProphetSeparation.Calibration.Normalized
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The shape certificate applies to an actual clock arc

The product of mass and clock speed is increasing, so the unknown
score scaling can be removed from the drift. This gives the last
hypothesis of the finite shape iteration.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift.Valid

open Set

open Clock Moment

variable {n : ℕ} {I : Instance n} {v : Selector n} {s : Schedule I v (720 / 1000)}
  {p a w : ℝ} (H : (actual s).Valid p a w)

include H

theorem drift_le {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (ht : u ≤ (actual s).terminal p a w *
      (∫ t in (0 : ℝ)..x, (actual s).normSurv p a w t)) :
    (actual s).driftRate p a w x ≤ speed s u := by
  have hw := H.score.1
  have he : w * u ≤ (actual s).position p a w x := by
    rw [H.position_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hw.le
  have h₀ := mul_nonneg hw.le hu
  have h₁ := speed_anti s h₀ (H.position_nonneg hx) he
  have h₂ : 0 ≤ speed s (w * u) := (actual s).bounds _ h₀ |>.1
  have h₃ : w * speed s (w * u) ≤ speed s u := by
    rcases hu.eq_or_lt with h | h
    · rw [← h, mul_zero] at h₂ ⊢
      exact mul_le_of_le_one_left h₂ H.score.2
    apply le_of_mul_le_mul_left _ h
    have ha := mass_speed_mono s h₀ hu (mul_le_of_le_one_left hu H.score.2)
    dsimp only at ha
    linarith only [ha]
  exact (mul_le_mul_of_nonneg_left h₁ (mul_nonneg H.mass.1 hw.le)).trans (by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hw.le h₂) H.mass.2).trans h₃)

/-- Normalize survival and its logarithmic rate for the shape iteration. -/
def profile : Shape.Profile s where
  b := (actual s).normSurv p a w
  f := (actual s).driftRate p a w
  k := Real.log (((actual s).normSurv p a w 0)⁻¹)
  l := (actual s).terminal p a w
  k_nonneg := Real.log_nonneg ((one_le_inv₀ (H.b_pos 0)).mpr
    ((H.b_mono zero_le_one).trans_eq H.b_one))
  lower := by
    rw [Real.exp_log (inv_pos.mpr (H.b_pos 0)), H.b_zero, inv_div]
    have ht := H.term
    have ha := H.pos
    field_simp
    linarith only [H.floor]
  upper := H.top
  cont := H.b_cont.continuousOn
  pos x _ := H.b_pos x
  mono := H.b_mono.monotoneOn _
  cont_f := H.f_cont.mono Icc_subset_Ici_self
  anti := H.f_anti.mono Icc_subset_Ici_self
  chord x hx := by
    have h := H.envelope.chord le_rfl hx.1 hx.2
    rw [← Real.le_log_iff_exp_le (H.b_pos x)]
    simp only [Real.log_inv] at h ⊢
    linarith only [h]
  tail x hx := by
    rw [← H.tail_log hx, Real.log_inv, neg_neg, Real.exp_log (H.b_pos x)]
  drift _ hx _ hu ht := H.drift_le hx.1 hu ht

theorem moments :
    61 / 100 ≤ mean ((actual s).normSurv p a w) ∧
    mean (fun x ↦ ((actual s).normSurv p a w x)⁻¹) ≤ 37 / 20 :=
  H.profile.moments

theorem range {x α : ℝ} (hx : 0 ≤ x) (hu : x ≤ 261 / 100) (ha : 0 ≤ α)
    (hs : α ≤ 1 - x / (261 / 100)) :
    let b := (actual s).normSurv p a w
    Quadratic.Range (mean (fun y ↦ (b y)⁻¹)) (mean (fun y ↦ ((b y)⁻¹) ^ 2)) x α (mean b) :=
  ⟨H.envelope.one_le, H.moments.2, H.envelope.variance, hx, hu, ha, hs, H.moments.1⟩

theorem comparison {x α : ℝ} (hx : 0 ≤ x) (hu : x ≤ 261 / 100) (ha : 0 ≤ α)
    (hs : α ≤ 1 - x / (261 / 100)) :
    let b := (actual s).normSurv p a w
    let h := fun y ↦ (b y)⁻¹
    let E := Quadratic.elasticity (mean h) (mean (fun y ↦ h y ^ 2)) x α (mean b)
    mean h * (mean h - 1) / (1 + x) ≤
      2 * mean (fun y ↦ h y ^ 2 * tail b y) - E * mean (fun y ↦ h y * tail b y) :=
  H.envelope.increment H.b_cont.continuousOn (fun y _ ↦ inv_mul_cancel₀ (H.b_pos y).ne')
    H.growth H.moments.1 H.moments.2 hx hu ha hs

end ProphetSeparation.Calibration.Drift.Valid
