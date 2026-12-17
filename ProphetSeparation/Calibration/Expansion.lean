module

public import ProphetSeparation.Calibration.Square
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact signed expansion at a common score

Center both quadratic moments at the nominal crossing. Equality of
scores permits subtracting the same multiple of the reciprocal survival
on both domains, including the extra interval.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

/-- Quadratic moment of t centered at the nominal endpoint of s. -/
def centered (s t : Slice) (C : ℝ → ℝ) (u e x : ℝ) :=
  t.h x ^ 2 * s.net C u x - e * t.h x

/-- Integrated difference of centered moments. -/
def difference (s t : Slice) (C : ℝ → ℝ) (u e : ℝ) :=
  areaTo (s.centered s C u e) s.L - areaTo (s.centered t C u e) t.L

/-- Tariff increase over the extra interval. -/
def extra (s t : Slice) (C : ℝ → ℝ) := areaTo C t.L - areaTo C s.L

/-- Endpoint deduction per unit tariff increase. -/
def credit (s t : Slice) := (t.J - t.w) / (1 + s.c * t.w)

/-- First-order price correction before reversing the integration order. -/
def linear (s t : Slice) (C : ℝ → ℝ) (u e : ℝ) :=
  areaTo (fun x ↦ s.tilted C u e x * s.B t x) s.L

variable {s t : Slice} {x y : ℝ}

variable {C : ℝ → ℝ} {u e : ℝ}

theorem centered_cont (s : Slice) (ht : t.Valid) (hc : Continuous C) (u e : ℝ) :
    Continuous (s.centered t C u e) :=
  ((ht.h_cont.pow 2).mul ((s.tail_cont hc).sub continuous_const)).sub
    (continuous_const.mul ht.h_cont)

theorem centered_area (s : Slice) (ht : t.Valid) (hc : Continuous C) (u e : ℝ) :
    areaTo (s.centered t C u e) t.L =
      t.M C - u * t.J - s.extra t C * t.J - e * t.w := by
  have hj : Continuous (fun x ↦ t.h x ^ 2) := ht.h_cont.pow 2
  have he : (fun x ↦ s.centered t C u e x) = fun x ↦
      (t.weighted C u x - s.extra t C * t.h x ^ 2) - e * t.h x := by
    ext x
    unfold centered weighted net tail extra
    ring
  have hf : Continuous (fun x ↦ t.weighted C u x - s.extra t C * t.h x ^ 2) :=
    (ht.weight_cont hc u).sub (continuous_const.mul hj)
  rw [areaTo, he, integral_sub (hf.intervalIntegrable _ _)
    ((ht.h_cont.intervalIntegrable _ _).const_mul _),
    integral_sub ((ht.weight_cont hc u).intervalIntegrable _ _)
      ((hj.intervalIntegrable _ _).const_mul _),
    ht.weight_area hc, integral_const_mul, integral_const_mul]
  rfl

namespace Shift

variable (H : Shift s t)
include H

theorem difference_eq (hc : Continuous C) (u e : ℝ) :
    s.difference t C u e =
      s.M C - t.M C + s.extra t C * t.J - u * (s.J - t.J) := by
  rw [difference, centered_area _ H.nom hc, centered_area _ H.act hc, H.score]
  rw [show s.extra s C = 0 by simp [extra]]
  ring

theorem credit_nonneg : 0 ≤ s.credit t :=
  div_nonneg (sub_nonneg.mpr H.act.w_le_J)
    (add_nonneg zero_le_one (mul_nonneg H.nom.c_nonneg H.act.w_pos.le))

theorem price_center (h : s.Offsets C u e) :
    t.price C s.c - s.Q C ≤
      t.beta s.c * (s.difference t C u e - s.credit t * s.extra t C) := by
  have hc := H.nom.c_nonneg
  have hw := H.act.w_pos
  have hj := H.nom.J_pos
  have ht := H.act.J_pos
  have he : 1 - t.beta s.c * t.J = -t.beta s.c * s.credit t := by
    unfold beta credit
    field_simp
    ring
  have hf : s.beta s.c * s.M C =
      t.beta s.c * (s.M C - s.c * s.M C / (1 + s.c * s.J) * (s.J - t.J)) := by
    unfold beta
    rw [← H.score]
    field_simp
    ring
  have hu := mul_le_mul_of_nonneg_right h.cap (sub_nonneg.mpr H.J_le)
  have hv := mul_le_mul_of_nonneg_left hu (H.act.beta_pos hc).le
  rw [price, Q, price, hf, H.difference_eq h.cont]
  have hh := congrArg (fun z ↦ z * s.extra t C) he
  unfold extra at *
  linarith only [hh, hv]

theorem centered_eq (hx : 0 ≤ x) (C : ℝ → ℝ) (u e : ℝ) :
    s.centered s C u e x - s.centered t C u e x =
      s.tilted C u e x * s.B t x - s.rho t * s.tilted C u e x +
        s.Y t x ^ 2 * s.adverse t C u e x := by
  have he := congrArg (fun z ↦ e * z) (H.first_identity hx)
  have ht := congrArg (fun z ↦ s.net C u x * z) (H.second_identity hx)
  rw [show s.B t x = s.Y t x + s.rho t by unfold Y; ring]
  unfold centered adverse tilted weighted
  linarith only [he, ht]

theorem expansion (h : s.Offsets C u e) :
    s.difference t C u e =
      s.linear t C u e +
      (∫ z in (0 : ℝ)..s.L, s.Y t z ^ 2 * s.adverse t C u e z) +
      s.rho t * (e * s.J - 2 * (s.N C - u * s.K)) -
      (∫ z in s.L..t.L, s.centered t C u e z) := by
  have ht := H.nom.tilt_cont h.cont u e
  have hf : Continuous (fun z ↦ s.tilted C u e z * s.B t z) := ht.mul (s.B_cont t)
  have hr : Continuous (fun z ↦ s.rho t * s.tilted C u e z) := continuous_const.mul ht
  have hq : Continuous (fun z ↦ s.Y t z ^ 2 * s.adverse t C u e z) :=
    ((s.Y_cont t).pow 2).mul (H.adverse_cont h)
  have hm := centered_cont s H.nom h.cont u e
  have hn := centered_cont s H.act h.cont u e
  have he : (∫ z in (0 : ℝ)..s.L, s.centered s C u e z - s.centered t C u e z) =
      ∫ z in (0 : ℝ)..s.L, s.tilted C u e z * s.B t z - s.rho t * s.tilted C u e z +
        s.Y t z ^ 2 * s.adverse t C u e z := by
    apply integral_congr
    rw [uIcc_of_le H.nom.time.1.le]
    exact fun _ hz ↦ H.centered_eq hz.1 C u e
  rw [integral_sub (hm.intervalIntegrable _ _) (hn.intervalIntegrable _ _),
    integral_add (f := fun z ↦ s.tilted C u e z * s.B t z - s.rho t * s.tilted C u e z)
      ((hf.sub hr).intervalIntegrable _ _) (hq.intervalIntegrable _ _),
    integral_sub (hf.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    integral_const_mul, H.nom.tilt_area h.cont, H.nom.cubic_area h.cont] at he
  rw [difference, ← areaTo_sub hn s.L t.L]
  unfold linear J areaTo
  linarith only [he]

end Shift

end ProphetSeparation.Calibration.Slice
