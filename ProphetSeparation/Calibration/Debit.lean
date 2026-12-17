module

public import ProphetSeparation.Calibration.ChordBound
public import ProphetSeparation.Calibration.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second derivative of the adjusted charge

Differentiate the quotient of the deduction by using the identity
obtained after clearing its denominator. The resulting formula
keeps the gap between the second and first moments explicit.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

open Grid

/-- Values used for the local second derivatives. -/
def data (s : Slice) : Core ℝ :=
  ⟨s.p, s.D.G s.L, costCurve s.L, s.w, s.J, s.K, s.M costCurve, s.N costCurve,
    s.fourth, s.fourthCost⟩

/-- Values of the six lag integrals. -/
def lagData (s : Slice) : LagData ℝ :=
  ⟨s.moment false 2 1, s.moment false 3 1, s.moment true 3 1,
    s.moment false 3 2, s.moment false 4 2, s.moment true 4 2⟩

/-- Price less the slope times rank. -/
def adjustedPrice (s : Slice) (σ : ℝ) := s.Q costCurve - σ * s.rank

/-- Evidence for a list of derivatives at a point of a slice family. -/
structure Direction (f : ℝ → Slice) (x : ℝ) (d : Calibration.Rates ℝ) : Prop where
  valid : (f x).Valid
  w : Twice (fun z ↦ (f z).w) d.w1 d.w2 x
  J : Twice (fun z ↦ (f z).J) d.J1 d.J2 x
  M : Twice (fun z ↦ (f z).M costCurve) d.M1 d.M2 x
  c : Twice (fun z ↦ (f z).c) d.c1 0 x
  rank : ∃ v, Twice (fun z ↦ (f z).rank) v d.R2 x
  primitive : ∃ v, Twice (fun z ↦ areaTo costCurve (f z).L) v d.F2 x

variable {s : Slice} {f : ℝ → Slice} {x : ℝ} {d : Calibration.Rates ℝ}

theorem Valid.B_pos (h : s.Valid) : 0 < s.data.B :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h.c_nonneg h.J_pos.le)

theorem Valid.loss_eq (h : s.Valid) (d : Calibration.Rates ℝ) :
    (s.data.A1 d * s.data.M + s.data.A * d.M1 -
      s.data.A * s.data.M / s.data.B * s.data.B1 d) / s.data.B = s.data.loss d := by
  have hw : 0 < s.data.w := h.w_pos
  have hb := h.B_pos
  have he : s.data.A * s.data.J / s.data.B - 1 = s.data.Z := by
    unfold Core.Z Core.A
    field_simp
    unfold Core.B
    ring
  rw [Core.loss, ← he, Core.X, Core.A1, Core.B1]
  ring

theorem price_data (s : Slice) :
    s.Q costCurve = areaTo costCurve s.L - s.data.A * s.data.M / s.data.B := by
  rw [Q, price, beta, div_mul_eq_mul_div]
  rfl

namespace Direction

variable (H : Direction f x d)
include H

theorem A : Twice (fun z ↦ (f z).data.A) ((f x).data.A1 d) ((f x).data.A2 d) x := by
  have ha := (H.w.recip H.valid.w_pos.ne').add H.c
  refine ha.congr ?_ ?_
  · change -(d.w1 / ((f x).w * (f x).w)) + d.c1 = d.c1 - d.w1 / ((f x).w * (f x).w)
    ring
  exact add_zero _

theorem B : Twice (fun z ↦ (f z).data.B) ((f x).data.B1 d) ((f x).data.B2 d) x := by
  have hb := (Twice.const 1 x).add (H.c.mul H.J)
  refine hb.congr ?_ ?_
  · exact zero_add _
  simp only [zero_mul, zero_add]
  rfl

theorem formula (σ : ℝ) : ∃ v, Twice (fun z ↦ (f z).adjustedPrice σ) v
    ((f x).data.adjustedSecond d σ) x := by
  obtain ⟨u, hu⟩ := H.primitive
  obtain ⟨w, hw⟩ := H.rank
  have ht := (H.A.mul H.M).div H.B H.valid.B_pos.ne'
  have he := (hu.sub ht).sub ((Twice.const σ x).mul hw)
  simp only [adjustedPrice, price_data]
  refine ⟨_, he.congr rfl ?_⟩
  change d.F2 - (((f x).data.A2 d * (f x).data.M + 2 * (f x).data.A1 d * d.M1 +
      (f x).data.A * d.M2) -
      2 * (f x).data.B1 d * (((f x).data.A1 d * (f x).data.M + (f x).data.A * d.M1 -
        (f x).data.A * (f x).data.M / (f x).data.B * (f x).data.B1 d) / (f x).data.B) -
      (f x).data.A * (f x).data.M / (f x).data.B * (f x).data.B2 d) / (f x).data.B -
      (0 * (f x).rank + 2 * 0 * w + σ * d.R2) = _
  rw [H.valid.loss_eq, Core.adjustedSecond, Core.X]
  ring

end Direction

end ProphetSeparation.Calibration.Slice
