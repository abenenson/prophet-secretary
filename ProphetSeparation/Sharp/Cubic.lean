module

public import ProphetSeparation.Sharp.Sound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolating the two survival tests

For fixed trigger and payment rates the residual is affine in the
survival of the named label. For either endpoint it is affine in the
Bezier controls. This avoids any discretization of the named label's
eligibility test.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Sharp

open Upper Set

/-- Coefficient of the named survival probability. -/
def Y (a : Point) (s : Step) : Cubic :=
  ⟨val a.y, val s.p.y, val s.q.y, val s.r.y⟩

/-- Constant term of the continuation bound. -/
def Z (a : Point) (s : Step) : Cubic :=
  ⟨val a.z, val s.p.z, val s.q.z, val s.r.z⟩

private theorem mix_cost (r : Rates) (u k b w x v m : ℝ) (p q : Cubic) :
    r.cost k b (blend u w x v m) (blend u p.a p.b p.c p.d) (blend u q.a q.b q.c q.d) =
      blend u (r.cost k b w p.a q.a) (r.cost k b x p.b q.b)
        (r.cost k b v p.c q.c) (r.cost k b m p.d q.d) := by
  unfold Rates.cost blend
  ring

private theorem mix_slope (k : ℕ) (a : Point) (s : Step) (t h x : ℝ) :
    let m := fun v : Point ↦ k*v.y+10*v.z
    (aux.controls (m a) (m s.p) (m s.q) (m s.r)).slope t h x =
      k*(Y a s).slope t h x + 10*(Z a s).slope t h x := by
  let m := fun v : Point ↦ k*v.y+10*v.z
  have e (v : Point) : unit aux.S (m v) = k * val v.y + 10 * val v.z := by
    change val (k*v.y+10*v.z) = _
    rw [val_add, val_mul, val_mul, Nat.cast_ofNat]
  simp only [Grid.controls, Cubic.slope, e, m, Y, Z, blend]
  ring

private theorem mix_time (w b n : ℕ) (t x : ℝ) (hh : 0 < val (3*n)) :
    blend ((x-t)/val (3*n)) (val w) (val (w+n*b))
      (val (w+2*(n*b))) (val (w+3*(n*b))) = val w + b*(x-t) := by
  have e : val (n*b) = b*val (3*n)/3 := by
    rw [Nat.mul_comm n, val_mul, val_mul, Nat.cast_ofNat]
    ring
  simp only [val_add, e, val_mul 2, val_mul 3, Nat.cast_ofNat, blend]
  rw [val_mul, Nat.cast_ofNat] at hh
  have hn : 0 < val n := by linarith
  field_simp
  ring

set_option maxHeartbeats 800000 in
private theorem endpoint (r : Rates) {k b w : ℕ} {a : Point} {s : Step}
    (hc : test k b w a s = true) {t x : ℝ}
    (hh : 0 < val (3*s.n)) (hx : (x-t)/val (3*s.n) ∈ Icc (0:ℝ) 1) :
    r.cost k b (val w + b*(x-t)) ((Y a s).eval t (val (3*s.n)) x)
      ((Z a s).eval t (val (3*s.n)) x) ≤
      r.C * (k*(Y a s).slope t (val (3*s.n)) x + 10*(Z a s).slope t (val (3*s.n)) x) := by
  let m := fun v : Point ↦ k*v.y+10*v.z
  let f := fun (u : ℕ) (v : Point) ↦ (rhs k b u v.y v.z : ℝ) / ((den:ℝ)*S^2)
  let q := aux.controls (m a) (m s.p) (m s.q) (m s.r)
  have H : q.checks (val (3*s.n)) (f w a) (f (w+s.n*b) s.p)
      (f (w+2*(s.n*b)) s.q) (f (w+3*(s.n*b)) s.r) :=
    Grid.four_sound (G := aux) (by decide +kernel) hc
  have h := mul_le_mul_of_nonneg_left (q.checks_le hh hx H) r.nn
  rw [blend_mul, show q.slope t (val (3*s.n)) x = _ from mix_slope k a s t _ x] at h
  refine le_trans ?_ h
  rw [← mix_time w b s.n t x hh]
  unfold Cubic.eval
  rw [mix_cost]
  exact blend_mono hx (r.price_bound _ _ _ _ _) (r.price_bound _ _ _ _ _)
    (r.price_bound _ _ _ _ _) (r.price_bound _ _ _ _ _)

private theorem between (r : Rates) {h b w y z dy dz : ℝ}
    (hh : h ∈ Icc (0.8:ℝ) 1)
    (h₈ : r.cost 8 b w y z ≤ r.C*(8*dy+10*dz))
    (h₁ : r.cost 10 b w y z ≤ r.C*(10*dy+10*dz)) :
    h*w*r.P - (h*y+z)*r.G + r.C*(w*r.R-y*r.F) + h*D.a*b*r.C ≤
      r.C*(h*dy+dz) := by
  have e := mul_le_mul_of_nonneg_left h₈ (sub_nonneg.mpr hh.2)
  have f := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hh.1)
  unfold Rates.cost at e f
  linarith only [e, f]

/-- Test both endpoints once on a segment and use the actual named survival `h`. -/
theorem interpolate_rates (r : Rates) {b w : ℕ} {a : Point} {s : Step}
    (h₈ : test 8 b w a s = true) (h₁ : test 10 b w a s = true) {t x h : ℝ}
    (hh : 0 < val (3*s.n)) (hx : (x-t)/val (3*s.n) ∈ Icc (0:ℝ) 1)
    (hm : h ∈ Icc (0.8:ℝ) 1) :
    let W := val w + b*(x-t)
    let y := (Y a s).eval t (val (3*s.n)) x
    let z := (Z a s).eval t (val (3*s.n)) x
    let dy := (Y a s).slope t (val (3*s.n)) x
    let dz := (Z a s).slope t (val (3*s.n)) x
    h*W*r.P - (h*y+z)*r.G + r.C*(W*r.R-y*r.F) + h*D.a*b*r.C ≤
      r.C*(h*dy+dz) := by
  apply between r hm
  · simpa using endpoint r h₈ hh hx
  · simpa using endpoint r h₁ hh hx

end ProphetSeparation.Sharp
