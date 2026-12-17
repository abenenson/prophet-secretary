module

public import ProphetSeparation.Calibration.Boundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The common-support fee and the signed density

Exchange the two integrations in the linear correction. The signed
density of the true arc is kept through its full support, including
the interval after the nominal crossing.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

/-- Second moment through x. -/
def j (s : Slice) := areaTo (fun z ↦ s.h z ^ 2)

/-- Third moment through x. -/
def k (s : Slice) := areaTo (fun z ↦ s.h z ^ 3)

/-- Weighted third moment through x. -/
def m (s : Slice) (C : ℝ → ℝ) := areaTo (fun z ↦ s.h z ^ 3 * s.tail C z)

/-- Signed density for a pointwise weight correction. -/
def density (s : Slice) (v : ℝ) (x : ℝ) := 1 - s.beta v * s.j x

/-- Weight of one unit of missing speed in the availability integral. -/
def base (W : ℝ → ℝ) (x : ℝ) := W x * (1 / (720 / 1000))

/-- Corrected fee before the nominal crossing, using actual second moments. -/
def initial (s t : Slice) (C W : ℝ → ℝ) (u e x : ℝ) :=
  base W x - W x * t.density s.c x + t.beta s.c * (s.p * areaTo (s.tilted C u e) x)

/-- Nominal prefix bound for the initial fee. -/
def inside (s t : Slice) (C W : ℝ → ℝ) (u e x : ℝ) :=
  W x * (1 / (720 / 1000) - 1) + t.beta s.c *
    ((W x - s.p * e) * s.j x + 2 * s.p * s.m C x - 2 * s.p * u * s.k x)

/-- Price between the nominal and actual crossings. -/
def middle (s : Slice) (W : ℝ → ℝ) (x : ℝ) :=
  W x * (1 / (720 / 1000) + (s.J - s.w) / (s.w * (1 + s.c * s.J)))

variable {s t : Slice} {C W A : ℝ → ℝ} {u e x : ℝ}

theorem Valid.density_cont (h : t.Valid) (v : ℝ) : Continuous (t.density v) :=
  continuous_const.sub (continuous_const.mul (areaTo_cont (h.h_cont.pow 2)))

theorem Valid.price_eq (h : t.Valid) (hc : Continuous C) (v : ℝ) :
    t.price C v = ∫ z in (0 : ℝ)..t.L, C z * t.density v z := by
  have hj : Continuous t.j := areaTo_cont (h.h_cont.pow 2)
  have hm : t.M C = ∫ z in (0 : ℝ)..t.L, C z * t.j z := h.M_eq hc
  rw [price, hm, ← integral_const_mul, areaTo, ← integral_sub (g := fun z ↦ t.beta v * (C z * t.j z))
    (hc.intervalIntegrable _ _)
    (((hc.mul hj).intervalIntegrable _ _).const_mul _)]
  apply integral_congr
  intro z _
  unfold density
  ring

theorem Valid.tilt_prefix_eq (h : s.Valid) (hc : Continuous C) (u e x : ℝ) :
    areaTo (s.tilted C u e) x = 2 * (s.m C x - u * s.k x) - e * s.j x := by
  have hm : Continuous (fun z ↦ s.h z ^ 3 * s.tail C z) :=
    (h.h_cont.pow 3).mul (s.tail_cont hc)
  have he : (∫ z in (0 : ℝ)..x, s.h z * s.weighted C u z) = s.m C x - u * s.k x := by
    rw [m, k, areaTo, areaTo, ← integral_const_mul, ← integral_sub (g := fun z ↦ u * s.h z ^ 3)
      (hm.intervalIntegrable _ _) (((h.h_cont.pow 3).intervalIntegrable _ _).const_mul _)]
    apply integral_congr
    intro z _
    unfold weighted net
    ring
  rw [areaTo, h.tilt_area hc, he]
  rfl

namespace Shift

variable (H : Shift s t)
include H

theorem linear_eq (hc : Continuous C) (u e : ℝ) :
    s.linear t C u e = ∫ z in (0 : ℝ)..s.L, s.p * areaTo (s.tilted C u e) z * s.deficit t z := by
  rw [show (fun z ↦ s.p * areaTo (s.tilted C u e) z * s.deficit t z) =
      fun z ↦ s.p * (s.deficit t z * areaTo (s.tilted C u e) z) by ext; ring,
    integral_const_mul, areaTo_exchange (s.deficit_cont t) (H.nom.tilt_cont hc u e),
    ← integral_const_mul]
  apply integral_congr
  intro z _
  unfold B tail
  ring

theorem replace_weight (hc : Continuous C) (ha : Continuous A)
    (he : ∀ z ∈ Icc (0 : ℝ) 1, C z - A z = W z * s.deficit t z) :
    t.price C s.c - t.price A s.c =
      ∫ z in (0 : ℝ)..t.L, W z * t.density s.c z * s.deficit t z := by
  have hd := H.act.density_cont s.c
  rw [H.act.price_eq hc, H.act.price_eq ha,
    ← integral_sub (f := fun z ↦ C z * t.density s.c z) (g := fun z ↦ A z * t.density s.c z)
      ((hc.mul hd).intervalIntegrable _ _) ((ha.mul hd).intervalIntegrable _ _)]
  apply integral_congr
  rw [uIcc_of_le H.act.time.1.le]
  intro z hz
  dsimp only
  rw [← sub_mul, he z ⟨hz.1, hz.2.trans H.act.time.2⟩]
  ring

theorem initial_le (hc : Continuous C) (hw : 0 ≤ W x) (hx : x ∈ Icc (0 : ℝ) s.L)
    (u e : ℝ) : s.initial t C W u e x ≤ s.inside t C W u e x := by
  have hj : t.j x ≤ s.j x := H.second_prefix hx
  have he := mul_le_mul_of_nonneg_left hj (mul_nonneg (H.act.beta_pos H.nom.c_nonneg).le hw)
  rw [initial, inside, H.nom.tilt_prefix_eq hc]
  unfold density base
  linarith only [he]

theorem middle_le (hw : 0 ≤ W x) (hx : x ∈ Icc s.L t.L) :
    base W x - W x * t.density s.c x ≤ s.middle W x := by
  have ha : t.j x ≤ t.J := by
    have hj : Continuous (fun z ↦ t.h z ^ 2) := H.act.h_cont.pow 2
    apply sub_nonneg.mp
    rw [J, j, areaTo_sub hj]
    exact integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _
  have hc := H.nom.c_nonneg
  have hj := H.act.J_pos
  have hk := H.nom.J_pos
  have hp := H.nom.w_pos
  have hb : t.beta s.c * t.J ≤ s.beta s.c * s.J := by
    unfold beta
    rw [H.score, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left H.J_le
      (show 0 ≤ 1 / s.w + s.c by positivity)]
  have he : s.beta s.c * s.J = 1 + (s.J - s.w) / (s.w * (1 + s.c * s.J)) := by
    unfold beta
    field_simp
    ring
  have hd := mul_le_mul_of_nonneg_left
    (((mul_le_mul_of_nonneg_left ha (H.act.beta_pos hc).le).trans hb).trans_eq he) hw
  unfold base density middle
  linarith only [hd]

end Shift

end ProphetSeparation.Calibration.Slice
