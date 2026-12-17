module

public import ProphetSeparation.Sharp.Motion
public import ProphetSeparation.Sharp.Interpolation
public import ProphetSeparation.Sharp.Cover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covering the full interval of possible sure-offer cutoffs

The coefficient 1/4 in the discrete bridge test pays for the whole
interval between consecutive knots, including either endpoint.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Sharp.Market

open Upper Set

private theorem allowance {l u m b : ℕ} (hl : l ≤ u)
    (h : (u-l)^2 + 4*S*m ≤ 4*S*b) :
    val m + (val u - val l)^2/4 ≤ val b := by
  have hs : 0 < S := by decide
  have he := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hl] at he
  push_cast at he
  unfold val unit
  field_simp
  linarith only [he]

private theorem ends {l m b : ℕ} {ks : List Knot}
    (hs : scan b l m ks = true) : l ≤ S := by
  induction ks generalizing l m with
  | nil =>
    simp only [scan, beq_iff_eq] at hs
    exact hs.le
  | cons k ks ih =>
    simp only [scan, bridge, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1.1.1.1.trans (ih hs.2)

variable {m : Market} (v : m.Valid)
include v

private theorem cells (hb : ∀ t ∈ Icc 0 1, m.excess t ≤ 2)
    {l c b : ℕ} {ks : List Knot}
    (h : scan b l c ks = true)
    (hc : score m.excess D.a (m.C 1*m.H 1) (val l) ≤ val c)
    (hcap : val c ≤ val b)
    {x : ℝ} (hx : x ∈ Icc (val l) 1) :
    score m.excess D.a (m.C 1*m.H 1) x ≤ val b := by
  induction ks generalizing l c with
  | nil =>
    simp only [scan, beq_iff_eq] at h
    rw [h, val_S] at hx hc
    rw [le_antisymm hx.2 hx.1]
    exact hc.trans hcap
  | cons k ks ih =>
    simp only [scan, bridge, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hl, hm⟩, hn⟩, hp⟩, hs⟩ := h
    have hu := ends hs
    have ht : score m.excess D.a (m.C 1*m.H 1) (val k.l) ≤ val k.cap := node v hu hp
    rcases le_total x (val k.l) with he | he
    · have hv := val_mono hu
      rw [val_S] at hv
      refine le_trans (interpolate v.reg hb (val_nn _) hv ⟨hx.1, he⟩) ?_
      rw [← max_add_add_right]
      exact max_le ((add_le_add hc le_rfl).trans (allowance hl hm))
        ((add_le_add ht le_rfl).trans (allowance hl hn))
    · exact ih hs ht (by linarith only [allowance hl hn, sq_nonneg (val k.l-val l)]) ⟨he,hx.2⟩

/-- Uniform upper bound for a market at an arbitrary sure opening. -/
theorem ceiling (hb : ∀ t ∈ Icc 0 1, m.excess t ≤ 2) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    score m.excess D.a (m.C 1*m.H 1) r ≤ val Cover.bound := by
  refine cells v hb Cover.complete ?_ (val_mono (by decide +kernel)) (by simpa using hr)
  exact node v (l := 0) (by decide) Cover.p0

end ProphetSeparation.Sharp.Market
