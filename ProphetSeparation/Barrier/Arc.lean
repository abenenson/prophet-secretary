module

public import ProphetSeparation.Barrier.Finite
public import ProphetSeparation.Upper.Cubic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From scalar differential inequalities to a finite-step barrier

On the cell `[l,u]` the initial reserve is at least `a * (u-l)`. The upper
function uses the maximal live weight, corresponding to cutoff `l`.
Subtracting `a` times this weight cancels the sure-payment term, including
at the kink. Right derivatives suffice throughout.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Barrier

open Upper Set Filter Topology MeasureTheory

/-- Sure-price term through the first phase in remaining time. -/
def bonus (a l t : ℝ) : ℝ := if t < l then a else 0

/-- A scalar path with the required upper slope, including its starting point. -/
def Piece (D : Profile) (l s x t y : ℝ) : Prop :=
  s ≤ t ∧ ∃ f : Arc s t x y, ∀ z ∈ Ico s t,
    gain D.p D.vs (weight l z) (f.val z) + bonus D.a l z ≤ f.slope z

namespace Piece

variable {D : Profile} {l u s t r x y z : ℝ}

theorem refl (D : Profile) (l s a : ℝ) : Piece D l s a s a :=
  ⟨le_rfl, ⟨fun _ ↦ a, fun _ ↦ 0, continuousOn_const, rfl, rfl, by simp⟩, by simp⟩

theorem trans (p : Piece D l s x t y) (q : Piece D l t y r z) : Piece D l s x r z := by
  obtain ⟨hst, A, ha⟩ := p
  obtain ⟨htr, B, hb⟩ := q
  refine ⟨hst.trans htr, A.glue B hst htr, fun w hw ↦ ?_⟩
  by_cases h : w < t
  · simpa only [Arc.glue, ite_eq_left h] using ha w ⟨hw.1, h⟩
  · simpa only [Arc.glue, ite_eq_right h] using hb w ⟨le_of_not_gt h, hw.2⟩

private theorem weight_deriv (a l t : ℝ) :
    HasDerivWithinAt (fun s ↦ a * weight l s) (bonus a l t) (Ioi t) t := by
  by_cases ht : t < l
  · have hd : HasDerivAt (fun s ↦ a * (1-l+s)) a t := by
      simpa using ((hasDerivAt_id' t).const_add (1-l)).const_mul a
    rw [bonus, ite_eq_left ht]
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · refine ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds).mono fun s hs ↦ ?_
      dsimp only
      rw [weight, min_eq_right (by linarith)]
    · rw [weight, min_eq_right (by linarith)]
  · rw [bonus, ite_eq_right ht]
    refine (hasDerivAt_const t (a * 1)).hasDerivWithinAt.congr ?_ ?_
    · intro x hx
      rw [weight, min_eq_left (by linarith [show t < x from hx])]
    · rw [weight, min_eq_left (by linarith)]

private theorem increment {f d : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ico 0 1, HasDerivWithinAt f (d x) (Ioi x) x)
    {m : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t)
    (hm : ∀ x ∈ Ioo s t, m ≤ d x) : (t - s) * m ≤ f t - f s := by
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst
    (hc.mono (Icc_subset_Icc hs ht))
    (fun x hx ↦ hd x ⟨hs.trans hx.1.le, hx.2.trans_le ht⟩)
    (integrableOn_const (C := m) measure_Icc_lt_top.ne) hm
  simpa using h

/-- A continuous certified trajectory yields a bound for every finite time step,
including steps which cross the cutoff. -/
theorem to_bound (p : Piece D l 0 x 1 y) (hl : l ∈ Icc (0 : ℝ) 1)
    (hx : D.a * (u-l) ≤ x) (hn : 0 ≤ x) :
    ∃ P : Bound D.a l u (gain D.p D.vs), P.Y 1 = y := by
  obtain ⟨_, A, ha⟩ := p
  have hm : MonotoneOn A.val (Icc 0 1) := by
    intro s hs t ht h
    have e : (t-s)*0 ≤ A.val t - A.val s := by
      refine increment A.cont A.deriv hs.1 ht.2 h fun z hz ↦ ?_
      have hw : 0 ≤ weight l z :=
        le_min zero_le_one (add_nonneg (sub_nonneg.mpr hl.2) (hs.1.trans hz.1.le))
      have hb : 0 ≤ bonus D.a l z := by unfold bonus; split; exact D.base; exact le_rfl
      exact (add_nonneg (D.gain_nonneg _ hw) hb).trans
        (ha z ⟨hs.1.trans hz.1.le, hz.2.trans_le ht.2⟩)
    simpa using e
  refine ⟨⟨A.val, hl.1, hl.2, hx.trans_eq A.left.symm, ?_, ?_⟩, A.right⟩
  · intro t ht
    exact (hn.trans_eq A.left.symm).trans (hm (left_mem_Icc.mpr zero_le_one) ht ht.1)
  intro t h ht hh ht'
  have h₁ : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
  have h₂ : t+h ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg ht hh, ht'⟩
  have hw : Continuous (fun z ↦ D.a * weight l z) :=
    continuous_const.mul (continuous_const.min (continuous_const.add continuous_id'))
  have hd (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (fun x ↦ A.val x - D.a * weight l x)
        (A.slope s - bonus D.a l s) (Ioi s) s :=
    (A.deriv s hs).sub (weight_deriv _ _ _)
  have he : h * (gain D.p D.vs (weight l t) (A.val t) - (A.val (t+h) - A.val t)) ≤
      (A.val (t+h) - D.a * weight l (t+h)) - (A.val t - D.a * weight l t) := by
    have hc : ContinuousOn (fun x ↦ A.val x - D.a * weight l x) (Icc 0 1) :=
      A.cont.sub hw.continuousOn
    conv_lhs => lhs; rw [← add_sub_cancel_left t h]
    refine increment hc hd ht ht' (by linarith) fun z hz ↦ ?_
    have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨ht.trans hz.1.le, hz.2.le.trans ht'⟩
    have hδ : weight l t ≤ weight l z + 0 := by
      rw [add_zero]
      exact min_le_min le_rfl (add_le_add le_rfl hz.1.le)
    have e := D.gain_le (δ := 0) le_rfl (sub_nonneg.mpr (hm h₁ h₂ (by linarith)))
      hδ (show A.val z ≤ A.val t + (A.val (t+h) - A.val t) by linarith [hm hz' h₂ hz.2.le])
    linarith only [e, ha z ⟨hz'.1, hz.2.trans_le ht'⟩]
  linarith only [he]

/-- A single cubic piece contained in one of the two phases. The four
controls use affine weights and a constant sure-payment term. -/
theorem cubic {q : Cubic} {w d n b : ℝ} (hn : 0 < n)
    (hs : (s+3*n ≤ l ∧ w = 1-l+s ∧ d = n ∧ b = D.a) ∨
      (l ≤ s ∧ w = 1 ∧ d = 0 ∧ b = 0))
    (hc : q.checks (3*n) (gain D.p D.vs w q.a + b)
      (gain D.p D.vs (w+d) q.b + b) (gain D.p D.vs (w+2*d) q.c + b)
      (gain D.p D.vs (w+3*d) q.d + b)) :
    Piece D l s q.a (s+3*n) q.d := by
  have hh : 0 < 3*n := by positivity
  refine ⟨le_add_of_nonneg_right hh.le, Arc.cubic q s hh, fun t ht ↦ ?_⟩
  let u := (t-s)/(3*n)
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le, (div_le_one hh).mpr (by linarith [ht.2])⟩
  have he : blend u w (w+d) (w+2*d) (w+3*d) = weight l t ∧ b = bonus D.a l t := by
    rcases hs with ⟨hs, rfl, rfl, rfl⟩ | ⟨hs, rfl, rfl, rfl⟩
    · have h := ht.2.trans_le hs
      rw [weight, min_eq_right (by linarith), bonus, ite_eq_left h]
      refine ⟨?_, rfl⟩
      unfold u blend
      field_simp
      ring
    · have h := hs.trans ht.1
      simp [weight, min_eq_left (show 1 ≤ 1-l+t by linarith), bonus, not_lt.mpr h, blend_const]
  have hg := blend_gain hu D.rate D.vs w (w+d) (w+2*d) (w+3*d) q.a q.b q.c q.d
  rw [he.1] at hg
  have hb : bonus D.a l t ≤ blend u b b b b := by rw [blend_const, he.2]
  exact ((add_le_add hg hb).trans_eq (blend_add ..)).trans (q.checks_le hh hu hc)

end Piece

end ProphetSeparation.Barrier
