module

public import ProphetSeparation.Calibration.Sums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordering slices on a rectangle

The two diagonal corners control the reciprocal and all remaining
lags. A larger crossing adds a nonnegative interval of integration.
The same order holds for the differences of consecutive moments.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

open Grid

/-- Coordinatewise order for two crossings on one clock. -/
structure Earlier (s t : Slice) : Prop where
  drift : s.D = t.D
  prob : s.p ≤ t.p
  time : s.L ≤ t.L

/-- Fourth moment of reciprocal survival. -/
def fourth (s : Slice) := areaTo (fun z ↦ s.h z ^ 4) s.L

/-- Fourth moment weighted by the remaining nominal tariff. -/
def fourthCost (s : Slice) := areaTo (fun z ↦ s.h z ^ 4 * s.tail costCurve z) s.L

variable {s t : Slice} {x y : ℝ}

theorem prefix_compare {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hle : ∀ z ∈ Icc (0 : ℝ) x, f z ≤ g z)
    (hpos : ∀ z ∈ Icc x y, 0 ≤ g z) : areaTo f x ≤ areaTo g y := by
  have hu : areaTo f x ≤ areaTo g x :=
    integral_mono_on hx (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hle
  refine hu.trans (sub_nonneg.mp ?_)
  rw [areaTo_sub hg]
  exact integral_nonneg hxy hpos

theorem Earlier.lag_le (h : Earlier s t) (z : ℝ) : s.lag z ≤ t.lag z := by
  rw [lag, lag, h.drift]
  exact sub_le_sub_right (t.D.T_mono h.time) _

theorem Earlier.tail_le (h : Earlier s t) (z : ℝ) :
    s.tail costCurve z ≤ t.tail costCurve z :=
  sub_le_sub_right (sub_nonneg.mp (cost_tail_pos (s := t) h.time)) _

theorem Earlier.valid (h : Earlier s t) (hs : s.p ∈ Icc (0 : ℝ) 1)
    (hl : s.L ∈ Ioc (0 : ℝ) 1) (ht : t.Valid) : s.Valid := by
  refine ⟨hs, hl, ht.pos.trans_le ?_⟩
  rw [a, a, h.drift]
  exact sub_le_sub_left (mul_le_mul h.prob (t.D.T_mono h.time) (t.D.T_nonneg _) ht.prob.1) _

theorem Earlier.h_le (h : Earlier s t) (hs : s.Valid) (ht : t.Valid)
    (hx : x ≤ s.L) : s.h x ≤ t.h x := by
  apply inv_anti₀ (t.D.level_pos ht.prob.1 ht.pos x)
  rw [level_eq, level_eq]
  exact sub_le_sub_left (mul_le_mul h.prob (h.lag_le x)
    (sub_nonneg.mpr (s.D.T_mono hx)) (hs.prob.1.trans h.prob)) _

/-- Ordered, valid crossings. -/
structure Pair (s t : Slice) : Prop extends Earlier s t where
  left : s.Valid
  right : t.Valid

namespace Pair

variable (H : Pair s t)
include H

theorem point (hx : x ≤ s.L) : s.h x ≤ t.h x :=
  H.toEarlier.h_le H.left H.right hx

theorem power (n : ℕ) (hx : 0 ≤ x) (hx' : x ≤ s.L) (hxy : x ≤ y) :
    areaTo (fun z ↦ s.h z ^ n) x ≤ areaTo (fun z ↦ t.h z ^ n) y := by
  refine prefix_compare (H.left.h_cont.pow _) (H.right.h_cont.pow _) hx hxy
    (fun z hz ↦ pow_le_pow_left₀ (H.left.h_pos _).le (H.point (hz.2.trans hx')) _)
    (fun _ _ ↦ pow_nonneg (H.right.h_pos _).le n)

theorem weighted (n : ℕ) (hx : 0 ≤ x) (hy : y ≤ t.L) (hx' : x ≤ s.L) (hxy : x ≤ y) :
    areaTo (fun z ↦ s.h z ^ n * s.tail costCurve z) x ≤
      areaTo (fun z ↦ t.h z ^ n * t.tail costCurve z) y := by
  refine prefix_compare ((H.left.h_cont.pow _).mul (s.tail_cont cost_cont))
    ((H.right.h_cont.pow _).mul (t.tail_cont cost_cont)) hx hxy ?_ ?_
  · intro z hz
    exact mul_le_mul (pow_le_pow_left₀ (H.left.h_pos _).le (H.point (hz.2.trans hx')) n)
      (H.toEarlier.tail_le z) (cost_tail_pos (hz.2.trans hx')) (pow_nonneg (H.right.h_pos _).le _)
  exact fun _ hz ↦ mul_nonneg (pow_nonneg (H.right.h_pos _).le _) (cost_tail_pos (hz.2.trans hy))

theorem w_le : s.w ≤ t.w :=
  prefix_compare H.left.h_cont H.right.h_cont H.left.time.1.le H.time
    (fun _ hz ↦ H.point hz.2) (fun _ _ ↦ (H.right.h_pos _).le)

theorem J_le : s.J ≤ t.J := H.power 2 H.left.time.1.le le_rfl H.time

theorem K_le : s.K ≤ t.K := H.power 3 H.left.time.1.le le_rfl H.time

theorem fourth_le : s.fourth ≤ t.fourth := H.power 4 H.left.time.1.le le_rfl H.time

theorem M_le : s.M costCurve ≤ t.M costCurve :=
  H.weighted 2 H.left.time.1.le le_rfl le_rfl H.time

theorem N_le : s.N costCurve ≤ t.N costCurve :=
  H.weighted 3 H.left.time.1.le le_rfl le_rfl H.time

theorem fourthCost_le : s.fourthCost ≤ t.fourthCost :=
  H.weighted 4 H.left.time.1.le le_rfl le_rfl H.time

theorem gap (n : ℕ) :
    areaTo (fun z ↦ s.h z ^ (n+1)) s.L - areaTo (fun z ↦ s.h z ^ n) s.L ≤
      areaTo (fun z ↦ t.h z ^ (n+1)) t.L - areaTo (fun z ↦ t.h z ^ n) t.L := by
  have he (a : ℝ) : a ^ (n+1) - a ^ n = a ^ n * (a-1) := by rw [pow_succ]; ring
  have hs := H.left.h_cont
  have ht := H.right.h_cont
  unfold areaTo
  rw [← integral_sub (f := fun z ↦ s.h z ^ (n+1)) (g := fun z ↦ s.h z ^ n)
        ((hs.pow _).intervalIntegrable _ _) ((hs.pow _).intervalIntegrable _ _),
      ← integral_sub (f := fun z ↦ t.h z ^ (n+1)) (g := fun z ↦ t.h z ^ n)
        ((ht.pow _).intervalIntegrable _ _) ((ht.pow _).intervalIntegrable _ _)]
  simp only [he]
  refine prefix_compare (f := fun z ↦ s.h z ^ n * (s.h z - 1))
    (g := fun z ↦ t.h z ^ n * (t.h z - 1)) ((hs.pow _).mul (hs.sub continuous_const))
    ((ht.pow _).mul (ht.sub continuous_const)) H.left.time.1.le H.time ?_ ?_
  · intro z hz
    have hh := H.point hz.2
    exact mul_le_mul (pow_le_pow_left₀ (H.left.h_pos z).le hh n)
      (sub_le_sub_right hh _) (sub_nonneg.mpr (H.left.one_le hz.2))
      (pow_nonneg (H.right.h_pos z).le n)
  exact fun _ hz ↦ mul_nonneg (pow_nonneg (H.right.h_pos _).le n)
    (sub_nonneg.mpr (H.right.one_le hz.2))

theorem gapJ : s.J - s.w ≤ t.J - t.w := by
  simpa only [pow_one] using! H.gap 1

theorem gapK : s.K - s.J ≤ t.K - t.J := H.gap 2

end Pair

end ProphetSeparation.Calibration.Slice
