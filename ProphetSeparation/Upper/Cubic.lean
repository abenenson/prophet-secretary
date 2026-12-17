module

public import ProphetSeparation.Upper.Comparison
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic upper functions

The derivative of a cubic Bézier curve can itself be written in the cubic
Bernstein basis. `segment_bound` uses the same four weights for time, value,
bonus and derivative. Convexity then gives a differential inequality throughout
the segment from just four inequalities on its controls.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Upper

open Set

/-- Evaluation in the cubic Bernstein basis. -/
def blend (u a b c d : ℝ) : ℝ :=
  (1 - u)^3 * a + 3 * u * (1 - u)^2 * b + 3 * u^2 * (1 - u) * c + u^3 * d

theorem blend_const (u a : ℝ) : blend u a a a a = a := by
  unfold blend
  ring

theorem blend_add (u a b c d w x y z : ℝ) :
    blend u a b c d + blend u w x y z = blend u (a+w) (b+x) (c+y) (d+z) := by
  unfold blend
  ring

theorem blend_mul (p u a b c d : ℝ) :
    p * blend u a b c d = blend u (p*a) (p*b) (p*c) (p*d) := by
  unfold blend
  ring

theorem blend_mono {u a b c d w x y z : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ha : a ≤ w) (hb : b ≤ x) (hc : c ≤ y) (hd : d ≤ z) :
    blend u a b c d ≤ blend u w x y z := by
  have h₀ := hu.1
  have h₁ := sub_nonneg.mpr hu.2
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity))) (mul_le_mul_of_nonneg_left hc (by positivity)))
    (mul_le_mul_of_nonneg_left hd (by positivity))

theorem blend_max {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (a b c d w x y z : ℝ) :
    max (blend u a b c d) (blend u w x y z) ≤
      blend u (max a w) (max b x) (max c y) (max d z) :=
  max_le (blend_mono hu (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _))
    (blend_mono hu (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))

theorem blend_gain {u p : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 ≤ p)
    (vs : List ℝ) (a b c d w x y z : ℝ) :
    gain p vs (blend u a b c d) (blend u w x y z) ≤
      blend u (gain p vs a w) (gain p vs b x) (gain p vs c y) (gain p vs d z) := by
  let f := fun (a w v : ℝ) ↦ max (a * v - w) 0
  have hf (v : ℝ) : f (blend u a b c d) (blend u w x y z) v ≤
      blend u (f a w v) (f b x v) (f c y v) (f d z v) := by
    have h := blend_max hu (a*v-w) (b*v-x) (c*v-y) (d*v-z) 0 0 0 0
    rw [blend_const] at h
    refine le_trans (le_of_eq ?_) h
    unfold f
    congr 1
    unfold blend
    ring
  have ht : total (f (blend u a b c d) (blend u w x y z)) vs ≤
      blend u (total (f a w) vs) (total (f b x) vs) (total (f c y) vs) (total (f d z) vs) := by
    induction vs with
    | nil => simp [total, blend_const]
    | cons v vs ih => exact (add_le_add (hf v) ih).trans_eq (blend_add ..)
  have h := add_le_add (le_refl (blend u a b c d)) (mul_le_mul_of_nonneg_left ht hp)
  rw [blend_mul, blend_add] at h
  exact h

/-- Four scalar controls, including both endpoints. -/
structure Cubic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Cubic

variable (q : Cubic)

/-- A polynomial piece on the segment starting at `s` of length `h`. -/
def eval (s h t : ℝ) : ℝ := blend ((t-s)/h) q.a q.b q.c q.d

/-- Derivative on a segment, expressed with the same four Bernstein weights. -/
def slope (s h t : ℝ) : ℝ :=
  blend ((t-s)/h) (3 * (q.b-q.a)) (q.b-q.a + 2 * (q.c-q.b))
    (2 * (q.c-q.b) + (q.d-q.c)) (3 * (q.d-q.c)) / h

theorem deriv (s h t : ℝ) : HasDerivAt (q.eval s h) (q.slope s h t) t := by
  let u := fun x : ℝ ↦ (x-s)/h
  have du : HasDerivAt u (1 / h) t := ((hasDerivAt_id' t).sub_const s).div_const h
  have dv := du.const_sub 1
  have d₀ := (dv.pow 3).mul_const q.a
  have d₁ := ((du.const_mul 3).mul (dv.pow 2)).mul_const q.b
  have d₂ := (((du.pow 2).const_mul 3).mul dv).mul_const q.c
  have d₃ := (du.pow 3).mul_const q.d
  convert ((d₀.add d₁).add d₂).add d₃ using 1
  · rfl
  · simp only [slope, blend, u, Nat.cast_ofNat, Pi.pow_apply]
    ring

theorem start (s h : ℝ) : q.eval s h s = q.a := by simp [eval, blend]

theorem finish (s : ℝ) {h : ℝ} (hh : 0 < h) : q.eval s h (s+h) = q.d := by
  simp [eval, blend, hh.ne']

/-- Four inequalities in units of the segment width, avoiding divisions by it. -/
def checks (h f₀ f₁ f₂ f₃ : ℝ) : Prop :=
  h * f₀ ≤ 3 * (q.b-q.a) ∧ h * f₁ ≤ q.b-q.a + 2 * (q.c-q.b) ∧
  h * f₂ ≤ 2 * (q.c-q.b) + (q.d-q.c) ∧ h * f₃ ≤ 3 * (q.d-q.c)

theorem checks_le {s h t f₀ f₁ f₂ f₃ : ℝ} (hh : 0 < h) (hu : (t-s)/h ∈ Icc (0 : ℝ) 1)
    (hc : q.checks h f₀ f₁ f₂ f₃) :
    blend ((t-s)/h) f₀ f₁ f₂ f₃ ≤ q.slope s h t := by
  rw [slope, le_div_iff₀ hh, mul_comm, blend_mul]
  exact blend_mono hu hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

end Cubic

/-- Differential inequalities on a segment checked at the four controls. -/
def Controls (D : Profile) (s h : ℝ) (q r : Cubic) : Prop :=
  q.checks h (gain D.p D.vs 1 q.a) (gain D.p D.vs 1 q.b)
    (gain D.p D.vs 1 q.c) (gain D.p D.vs 1 q.d) ∧
  r.checks h (gain D.p D.vs s r.a + max D.a q.a)
    (gain D.p D.vs (s+h/3) r.b + max D.a q.b)
    (gain D.p D.vs (s+2*h/3) r.c + max D.a q.c)
    (gain D.p D.vs (s+h) r.d + max D.a q.d)

/-- Convexity promotes control inequalities to the entire segment. -/
theorem segment_bound {D : Profile} {s h t : ℝ} {q r : Cubic}
    (hh : 0 < h) (hc : Controls D s h q r) (ht : t ∈ Icc s (s+h)) :
    gain D.p D.vs 1 (q.eval s h t) ≤ q.slope s h t ∧
    gain D.p D.vs t (r.eval s h t) + max D.a (q.eval s h t) ≤ r.slope s h t := by
  let u := (t-s)/h
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le,
    (div_le_one hh).mpr (by linarith [ht.2])⟩
  constructor
  · have ha := blend_gain hu D.rate D.vs 1 1 1 1 q.a q.b q.c q.d
    rw [blend_const] at ha
    exact ha.trans (q.checks_le hh hu hc.1)
  · have hy := blend_gain hu D.rate D.vs s (s+h/3) (s+2*h/3) (s+h) r.a r.b r.c r.d
    have he : blend u s (s+h/3) (s+2*h/3) (s+h) = t := by
      unfold u blend
      field_simp
      ring
    rw [he] at hy
    have hm := blend_max hu D.a D.a D.a D.a q.a q.b q.c q.d
    rw [blend_const] at hm
    exact ((add_le_add hy hm).trans_eq (blend_add ..)).trans (r.checks_le hh hu hc.2)

open Filter Topology

/-- A scalar path has the indicated right derivative except at its final endpoint. -/
structure Arc (s t a b : ℝ) where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  cont : ContinuousOn val (Icc s t)
  left : val s = a
  right : val t = b
  deriv : ∀ x ∈ Ico s t, HasDerivWithinAt val (slope x) (Ioi x) x

namespace Arc

variable {s t u a b c : ℝ}

/-- Use the right-hand piece at the joining point. -/
def glue (f : Arc s t a b) (g : Arc t u b c) (hst : s ≤ t) (htu : t ≤ u) :
    Arc s u a c where
  val x := if x < t then f.val x else g.val x
  slope x := if x < t then f.slope x else g.slope x
  cont := by
    rw [← Icc_union_Icc_eq_Icc hst htu,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    constructor
    · refine f.cont.congr fun x hx ↦ ?_
      rcases hx.2.eq_or_lt with rfl | h
      · simp [f.right, g.left]
      · exact ite_eq_left h
    · exact g.cont.congr fun _ hx ↦ ite_eq_right (not_lt.mpr hx.1)
  left := by
    rcases hst.eq_or_lt with h | h
    · subst s
      simp [g.left, ← f.right, f.left]
    · simp [h, f.left]
  right := by simp [not_lt.mpr htu, g.right]
  deriv := by
    intro x hx
    by_cases h : x < t
    · rw [ite_eq_left h]
      refine (f.deriv x ⟨hx.1, h⟩).congr_of_eventuallyEq ?_ (ite_eq_left h)
      exact (eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds |>.mono
        fun _ hy ↦ ite_eq_left hy
    · rw [ite_eq_right h]
      exact (g.deriv x ⟨le_of_not_gt h, hx.2⟩).congr
        (fun _ hy ↦ ite_eq_right (not_lt.mpr ((le_of_not_gt h).trans (le_of_lt hy))))
        (ite_eq_right h)

/-- A single cubic arc. -/
def cubic (q : Cubic) (s : ℝ) {h : ℝ} (hh : 0 < h) : Arc s (s+h) q.a q.d where
  val := q.eval s h
  slope := q.slope s h
  cont := fun x _ ↦ (q.deriv s h x).continuousAt.continuousWithinAt
  left := q.start s h
  right := q.finish s hh
  deriv := fun x _ ↦ (q.deriv s h x).hasDerivWithinAt

end Arc

/-- Attainable certified endpoints on an arbitrary time interval. -/
def Trace (D : Profile) (s a y t b z : ℝ) : Prop :=
  s ≤ t ∧ ∃ A : Arc s t a b, ∃ Y : Arc s t y z, ∀ x ∈ Ico s t,
    gain D.p D.vs 1 (A.val x) ≤ A.slope x ∧
    gain D.p D.vs x (Y.val x) + max D.a (A.val x) ≤ Y.slope x

namespace Trace

variable {D : Profile} {s t u a b c x y z : ℝ}

theorem single {h : ℝ} {q r : Cubic} (hh : 0 < h) (hc : Controls D s h q r) :
    Trace D s q.a r.a (s+h) q.d r.d :=
  ⟨le_add_of_nonneg_right hh.le, Arc.cubic q s hh, Arc.cubic r s hh,
    fun _ ht ↦ segment_bound hh hc (Ico_subset_Icc_self ht)⟩

theorem refl (D : Profile) (s a x : ℝ) : Trace D s a x s a x := by
  have arc (v : ℝ) : Nonempty (Arc s s v v) :=
    ⟨⟨fun _ ↦ v, fun _ ↦ 0, continuousOn_const, rfl, rfl, by simp⟩⟩
  exact ⟨le_rfl, (arc a).some, (arc x).some, by simp⟩

theorem trans (l : Trace D s a x t b y) (r : Trace D t b y u c z) :
    Trace D s a x u c z := by
  obtain ⟨hst, A, Y, hl⟩ := l
  obtain ⟨htu, B, Z, hr⟩ := r
  refine ⟨hst.trans htu, A.glue B hst htu, Y.glue Z hst htu, fun w hw ↦ ?_⟩
  by_cases h : w < t
  · simpa only [Arc.glue, ite_eq_left h] using hl w ⟨hw.1, h⟩
  · simpa only [Arc.glue, ite_eq_right h] using hr w ⟨le_of_not_gt h, hw.2⟩

theorem envelope (h : Trace D 0 0 0 1 a y) :
    ∃ E : Envelope D, E.A 1 = a ∧ E.Y 1 = y := by
  obtain ⟨_, A, Y, h⟩ := h
  refine ⟨⟨A.val, Y.val, A.slope, Y.slope, A.cont, Y.cont, A.left.ge, Y.left.ge,
    ?_, ?_, ?_, ?_⟩, A.right, Y.right⟩
  · exact fun _ ht ↦ A.deriv _ (Ioo_subset_Ico_self ht)
  · exact fun _ ht ↦ Y.deriv _ (Ioo_subset_Ico_self ht)
  · exact fun _ ht ↦ (h _ (Ioo_subset_Ico_self ht)).1
  · exact fun _ ht ↦ (h _ (Ioo_subset_Ico_self ht)).2

end Trace

end ProphetSeparation.Upper
