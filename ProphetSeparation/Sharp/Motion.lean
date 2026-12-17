module

public import ProphetSeparation.Sharp.Cubic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating the continuation potential

The ordinary stock is `C`, the named survival is `H`. Both vary in
forward time. In remaining time the two cubic coordinates give the
potential `C * (H * (Y - a W) + Z)`. The subtraction prices the sure
label separately, so that its arbitrary test enters only through its
survival function.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Sharp

open Set MeasureTheory Upper

/-- Stocks, stopping densities and payment densities of the two populations. -/
structure Market where
  C : ℝ → ℝ
  H : ℝ → ℝ
  P : ℝ → ℝ
  G : ℝ → ℝ
  R : ℝ → ℝ
  F : ℝ → ℝ

namespace Market

variable (m : Market)

/-- Density of rewards in excess of the sure offer. -/
def excess (t : ℝ) :=
  m.H t * (m.P t - D.a*m.G t) + m.C t * (m.R t - D.a*m.F t)

/-- The differential and rate constraints on a market. -/
structure Valid : Prop where
  c : Continuous m.C
  h : Continuous m.H
  c0 : m.C 0 = 1
  h0 : m.H 0 = 1
  dc : ∀ t, HasDerivWithinAt m.C (-m.G t) (Ici t) t
  dh : ∀ t, HasDerivWithinAt m.H (-m.F t) (Ici t) t
  cn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ m.C t
  band : ∀ t ∈ Icc (0:ℝ) 1, m.H t ∈ Icc (0.8:ℝ) 1
  core : ∀ t ∈ Icc (0:ℝ) 1, ∀ w y : ℝ, 0 ≤ w → 0 ≤ y →
    w*m.P t - y*m.G t ≤ m.C t * (100000000 / 99999999 * gain D.p D.vs w y)
  mark : ∀ t ∈ Icc (0:ℝ) 1, ∀ w y : ℝ, 0 ≤ w → 0 ≤ y →
    w*m.R t - y*m.F t ≤ weigh (fun v ↦ max (w*v-y) 0) marks
  reg : Date.Regular m.excess

/-- Potential at a discrete endpoint, written in remaining time. -/
def potential (l t : ℝ) (a : Point) : ℝ :=
  m.C (1-t) * (m.H (1-t) * (val a.y - D.a * min 1 (l+t)) + val a.z)

/-- Integrand at a sure-label cutoff `l`. -/
def bill (l u : ℝ) := min 1 (l+(1-u)) * m.excess u

variable {m} (v : m.Valid)
include v

theorem regular (l : ℝ) : Date.Regular (m.bill l) :=
  (Date.regular_of_continuous (continuous_const.min
    (continuous_const.add (continuous_const.sub continuous_id')))).mul v.reg

private theorem cubic_bound (p q : Cubic) (l t d b w : ℝ) (hd : 0 < d)
    (hw : ∀ x ∈ Icc t (t+d), min 1 (l+x) = w + b*(x-t))
    (hc : ∀ u ∈ Ioo (1-(t+d)) (1-t),
      let W := w + b*(1-u-t)
      let y := p.eval t d (1-u)
      let z := q.eval t d (1-u)
      m.H u*W*m.P u - (m.H u*y+z)*m.G u + m.C u*(W*m.R u-y*m.F u) +
        m.H u*D.a*b*m.C u ≤ m.C u*(m.H u*p.slope t d (1-u)+q.slope t d (1-u))) :
    (∫ u in (1-(t+d))..(1-t), m.bill l u) ≤
      m.C (1-(t+d))*(m.H (1-(t+d))*(p.d-D.a*min 1 (l+(t+d)))+q.d) -
      m.C (1-t)*(m.H (1-t)*(p.a-D.a*min 1 (l+t))+q.a) := by
  let W := fun u ↦ w + b*(1-u-t)
  let y := fun u ↦ p.eval t d (1-u)
  let z := fun u ↦ q.eval t d (1-u)
  let f := fun u ↦ -(m.C u*(m.H u*(y u-D.a*W u)+z u))
  let g := fun u ↦ -((-m.G u)*(m.H u*(y u-D.a*W u)+z u) +
    m.C u*((-m.F u)*(y u-D.a*W u)+
      m.H u*(-p.slope t d (1-u)-D.a*(-b)) + -q.slope t d (1-u)))
  have df (u : ℝ) : HasDerivWithinAt f (g u) (Ici u) u := by
    have du : HasDerivAt (fun x ↦ 1-x) (-1) u := (hasDerivAt_id' u).const_sub 1
    have dw : HasDerivAt W (-b) u := by
      simpa only [mul_neg, mul_one] using (((du.sub_const t).const_mul b).const_add w)
    have dy : HasDerivAt y (-p.slope t d (1-u)) u := by
      simpa only [mul_neg, mul_one, Function.comp_def] using (p.deriv t d (1-u)).comp u du
    have dz : HasDerivAt z (-q.slope t d (1-u)) u := by
      simpa only [mul_neg, mul_one, Function.comp_def] using (q.deriv t d (1-u)).comp u du
    exact ((v.dc u).mul (((v.dh u).mul
      (dy.sub (dw.const_mul D.a)).hasDerivWithinAt).add dz.hasDerivWithinAt)).neg
  have cf : Continuous f := by
    have cy : Continuous y :=
      (show Continuous (p.eval t d) from continuous_iff_continuousAt.mpr fun u ↦ (p.deriv t d u).continuousAt).comp
        (continuous_const.sub continuous_id')
    have cz : Continuous z :=
      (show Continuous (q.eval t d) from continuous_iff_continuousAt.mpr fun u ↦ (q.deriv t d u).continuousAt).comp
        (continuous_const.sub continuous_id')
    have cw : Continuous W := continuous_const.add (continuous_const.mul
      ((continuous_const.sub continuous_id').sub continuous_const))
    exact (v.c.mul ((v.h.mul (cy.sub (continuous_const.mul cw))).add cz)).neg
  have hab : 1-(t+d) ≤ 1-t := by linarith
  have hi : IntegrableOn (m.bill l) (Icc (1-(t+d)) (1-t)) := by
    simpa only [uIcc_of_le hab] using
      ((intervalIntegrable_iff').mp ((regular v l).int (1-(t+d)) (1-t)))
  have hb (u : ℝ) (hu : u ∈ Ioo (1-(t+d)) (1-t)) : m.bill l u ≤ g u := by
    have h := hc u hu
    dsimp only [bill, excess, g, W, y, z]
    rw [hw (1-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    linarith only [h]
  have hs := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab cf.continuousOn
    (fun u _ ↦ (df u).mono Ioi_subset_Ici_self) hi hb
  refine hs.trans_eq ?_
  simp only [f, y, z, W, sub_sub_cancel, Cubic.finish _ _ hd, Cubic.start,
    hw t (left_mem_Icc.mpr (by linarith)), hw (t+d) (right_mem_Icc.mpr (by linarith))]
  ring

omit v in
theorem val_mono {i j : ℕ} (h : i ≤ j) : val i ≤ val j := unit_mono h

private theorem increment {l t : ℕ} {a : Point} {s : Step}
    (hs : segment l t a s = true) (ht : t+3*s.n ≤ S) :
    (∫ u in (1-val (t+3*s.n))..(1-val t), m.bill (val l) u) ≤
      m.potential (val l) (val (t+3*s.n)) s.r - m.potential (val l) (val t) a := by
  simp only [segment, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hn, he⟩, h₈⟩, h₁⟩ := hs
  let w := min S (l+t)
  let b := if l+t < S then 1 else 0
  have hd : 0 < val (3*s.n) := by
    have hs' : 0 < S := by decide
    unfold val unit
    positivity
  have hw (x : ℝ) (hx : x ∈ Icc (val t) (val t + val (3*s.n))) :
      min 1 (val l + x) = val w + (b:ℝ)*(x - val t) := by
    by_cases h : l+t < S
    · have e := val_mono (he.resolve_right (not_le.mpr h))
      rw [val_add, val_add, val_S] at e
      rw [min_eq_right (by linarith [hx.2]), show w = l+t from min_eq_right h.le,
        val_add, show b = 1 from ite_eq_left h, Nat.cast_one]
      ring
    · have e := val_mono (le_of_not_gt h)
      rw [val_add, val_S] at e
      rw [min_eq_left (by linarith [hx.1]), show w = S from min_eq_left (le_of_not_gt h),
        val_S, show b = 0 from ite_eq_right h, Nat.cast_zero, zero_mul, add_zero]
  rw [val_add]
  refine cubic_bound v (Y a s) (Z a s) _ _ _ b (val w) hd hw ?_
  intro u hu
  have e := val_mono ht
  rw [val_add, val_S] at e
  have hi : u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2, val_nn t]⟩
  let r : Rates := ⟨m.C u, m.P u, m.G u, m.R u, m.F u, v.cn u hi, v.core u hi, v.mark u hi⟩
  exact interpolate_rates r h₈ h₁ (t := val t) (x := 1-u) hd
    ⟨div_nonneg (by linarith [hu.2]) hd.le, (div_le_one hd).mpr (by linarith [hu.1])⟩
    (v.band u hi)

private theorem telescope {l cap t : ℕ} {a : Point} {ss : List Step}
    (h : path l cap t a ss = true) :
    t ≤ S ∧ (∫ u in (0:ℝ)..(1-val t), m.bill (val l) u) ≤
      val cap - D.a - m.potential (val l) (val t) a := by
  induction ss generalizing t a with
  | nil =>
    simp only [path, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hc⟩ := h
    have e := val_mono hc
    rw [val_add] at e
    refine ⟨le_rfl, ?_⟩
    rw [val_S, sub_self, intervalIntegral.integral_same, potential, sub_self, v.c0, v.h0,
      min_eq_left (by linarith [val_nn l])]
    linarith
  | cons s ss ih =>
    rw [path, Bool.and_eq_true] at h
    obtain ⟨ht, hr⟩ := ih h.2
    refine ⟨by omega, ?_⟩
    have hs := increment v h.1 ht
    have hR := regular v (val l)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1-val (t+3*s.n))
      (hR.int _ _) (hR.int _ _)]
    linarith only [hr, hs]

/-- At a checked cutoff, the integral and terminal terms are jointly paid. -/
theorem node {l cap : ℕ} {ss : List Step} (hl : l ≤ S)
    (h : path l cap 0 ⟨0,0⟩ ss = true) :
    D.a - D.a*val l*(m.C 1*m.H 1) + (∫ u in (0:ℝ)..1, m.bill (val l) u) ≤ val cap := by
  have he := val_mono hl
  rw [val_S] at he
  have ha := (telescope v h).2
  simp only [potential, val_zero, sub_zero, add_zero, min_eq_right he] at ha
  linarith only [ha]

end Market

end ProphetSeparation.Sharp
