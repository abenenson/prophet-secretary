module

public import ProphetSeparation.Calibration.IntegerFee
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clipping prefixes at the crossing

For a column that reaches the crossing, use the last available
prefix. Both the lower and the upper clip are valid at every
interior deficit location before the nominal crossing.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Slice

variable {a : Calc} {v : Rates} {s t : Slice} {b : Cell} {i W : ℕ} {z : ℝ}

/-- The fee coefficients and the prefix witnesses use the same vertices. -/
structure Linked (a : Calc) (b : Cell) (s t : Slice) : Prop extends State a b.rates s t where
  start : b.start = a.d.z
  finish : b.finish = a.e.z
  delta : b.delta = 22158113379
  jHigh : b.sums.jHigh = a.e.sums.jHigh
  nHigh : b.sums.nHigh = a.e.sums.nHigh
  jLow : b.sums.jLow = a.d.sums.jLow
  kLow : b.sums.kLow = a.d.sums.kLow

theorem linked (hs : State a b.rates s t) (hb : b.link a.d a.e = true) :
    Linked a b s t := by
  simp only [Cell.link, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨dx, ex⟩, δ⟩, j⟩, m⟩, l⟩, k⟩ := hb
  exact ⟨hs, dx, ex, δ, j, m, l, k⟩

theorem mark_nn (i : ℕ) : 0 ≤ mark i := by unfold mark; positivity

namespace Linked

variable (H : Linked a b s t)
include H

theorem prefixes_low (hz : z ∈ band i) :
    val (b.lo i) ≤ s.j z ∧ val (b.k i) ≤ s.k z := by
  rw [Cell.lo, Cell.k, H.jLow, H.kLow, H.start]
  let j := min i a.d.z
  have hj : j ≤ a.d.z := min_le_right _ _
  have ht : mark j ≤ a.d.arc.L := mark_mono hj
  have hx : mark j ≤ z := (mark_mono (min_le_left i a.d.z)).trans hz.1.le
  exact ⟨(H.sw.prefix_j_lower hj).trans (H.left.power 2 (mark_nn j) ht hx),
    (H.sw.prefix_k_lower hj).trans (H.left.power 3 (mark_nn j) ht hx)⟩

theorem prefixes_high (hz : z ∈ band i) (hl : z < s.L) :
    s.j z ≤ val (b.hi i) ∧ s.m costCurve z ≤ val (b.m i) := by
  rw [Cell.hi, Cell.m, H.jHigh, H.nHigh, H.finish]
  let j := min (i+1) a.e.z
  have hj : j ≤ a.e.z := min_le_right _ _
  have ht : mark j ≤ a.e.arc.L := mark_mono hj
  have hx : z ≤ mark j := by
    rw [show j = min (i+1) a.e.z from rfl, mark_mono.map_min]
    exact le_min hz.2 (hl.le.trans H.right.time)
  have h₀ := (mark_nn i).trans hz.1.le
  exact ⟨(H.right.power 2 h₀ hl.le hx).trans (H.ne.prefix_j_upper hj),
    (H.right.weighted 3 h₀ ht hl.le hx).trans (H.ne.prefix_n_upper hj)⟩

theorem before (hz : z ∈ band i) (hl : z < s.L) : i < b.finish := by
  rw [H.finish]
  exact lt_of_not_ge fun h ↦ (hz.1.trans hl).not_ge (H.right.time.trans (mark_mono h))

theorem after (hz : z ∈ band i) (hl : s.L < z) : b.start < i + 1 := by
  rw [H.start]
  exact lt_of_not_ge fun h ↦ hl.not_ge (hz.2.trans ((mark_mono h).trans H.left.time))

theorem raw_le (hi : i < 128) (hz : z ∈ band i) (hl : z < s.L) :
    (ratio z - s.p * value a.offset) * s.j z + 2 * s.p * s.m costCurve z -
      2 * s.p * value a.u * s.k z ≤
    twiceScaled (b.rates.raw (col i).weight (b.hi i) (b.lo i) (b.m i) (b.k i)) := by
  obtain ⟨hj, hk⟩ := H.prefixes_low hz
  obtain ⟨hu, hm⟩ := H.prefixes_high hz hl
  have hw : ratio z - s.p * value a.offset ≤
      val (col i).weight + val b.rates.minus - val b.rates.plus := by
    linarith only [ratio_le_weight hi hz, H.signed]
  have ht := mul_le_mul_of_nonneg_right hw ((val_nonneg _).trans hj)
  have hn := mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) H.move.nom.prob.1)
  have hp := mul_le_mul_of_nonneg_right H.twice (val_nonneg (b.m i))
  have hd := mul_le_mul H.discount hk (val_nonneg _) ((val_nonneg _).trans H.discount)
  exact (sub_le_sub (add_le_add ht (hn.trans hp)) hd).trans
    (b.rates.raw_le _ _ _ hu hj)

end Linked

end ProphetSeparation.Calibration.Grid
