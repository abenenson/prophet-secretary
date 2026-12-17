module

public import ProphetSeparation.Calibration.Diagonal
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite differences enclose lag moments

Recover the once and twice weighted moments by clearing powers of
the prior. For zero prior, use nonnegativity at the bottom edge.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Box Slice

variable {d e : Vertex} {s : Slice}

theorem cancel_fit {a b : Box} {x y : ℝ} (ha : a.Fits (y * x)) (hb : b.Fits y) :
    (a / b).Fits x := by
  intro h
  have ht : (a.ok && (b.ok && decide (0 < b.lo))) = true := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  have he := (value_pos ht.2.2).trans_le (hb ht.2.1).1
  have hr := ha.div hb h
  rwa [mul_div_cancel_left₀ _ he.ne'] at hr

theorem lag_first (H : s.Valid) (b : Bool) (m : ℕ) :
    s.moment b (m+1) 0 - s.moment b m 0 = s.p * s.moment b (m+1) 1 :=
  (H.lag_step b m 0).symm

theorem lag_twice (H : s.Valid) (b : Bool) (m : ℕ) :
    s.moment b (m+2) 0 - 2 * s.moment b (m+1) 0 + s.moment b m 0 =
      s.p * s.p * s.moment b (m+2) 2 := by
  rw [mul_assoc, H.lag_step b (m+1) 1, mul_sub, H.lag_step b (m+1) 0, H.lag_step b m 0]
  ring

theorem first_fit {a j p : Box} (H : s.Valid) (b : Bool) (m : ℕ)
    (hp : p.Fits s.p) (ha : a.Fits (s.moment b (m+1) 0)) (hj : j.Fits (s.moment b m 0)) :
    ((a - j) / p).Fits (s.moment b (m+1) 1) := by
  refine cancel_fit ?_ hp
  rw [← lag_first H]
  exact ha.sub hj

theorem twice_fit {a j k p : Box} (H : s.Valid) (b : Bool) (m : ℕ)
    (hp : p.Fits s.p) (ha : a.Fits (s.moment b (m+2) 0)) (hj : j.Fits (s.moment b (m+1) 0))
    (hk : k.Fits (s.moment b m 0)) :
    ((a - 2 * j + k) / (p * p)).Fits (s.moment b (m+2) 2) := by
  refine cancel_fit ?_ (hp.mul hp)
  rw [← lag_twice H]
  exact (ha.sub (two_box.mul hj)).add hk

theorem lag_values {a : Core Box} (H : s.Valid) (A : Bounds a s.data) :
    LagBounds (powerDiff a) s.lagData := by
  have w : a.w.Fits (s.moment false 1 0) := by rw [moment_w]; exact A.w
  have j : a.J.Fits (s.moment false 2 0) := by rw [moment_J]; exact A.J
  have k : a.K.Fits (s.moment false 3 0) := by rw [moment_K]; exact A.K
  have m : a.M.Fits (s.moment true 2 0) := by rw [moment_M]; exact A.M
  have n : a.N.Fits (s.moment true 3 0) := by rw [moment_N]; exact A.N
  have f : a.K4.Fits (s.moment false 4 0) := by rw [moment_fourth]; exact A.K4
  have g : a.N4.Fits (s.moment true 4 0) := by rw [moment_fourthCost]; exact A.N4
  exact ⟨first_fit H false 1 A.p j w, first_fit H false 2 A.p k j, first_fit H true 2 A.p n m,
    twice_fit H false 1 A.p k j w, twice_fit H false 2 A.p f k j, twice_fit H true 2 A.p g n m⟩

theorem lag_span {a b : Box} {zero : Bool} {x y z : ℝ}
    (ha : a.Fits x) (hb : b.Fits y) (hz : 0 ≤ z) (hl : x ≤ z) (hu : z ≤ y) :
    (lagSpan zero a b).Fits z := by
  intro h
  have ht : ((zero || a.ok) && b.ok) = true := h
  rw [Bool.and_eq_true, Bool.or_eq_true] at ht
  refine ⟨?_, hu.trans (hb ht.2).2⟩
  change value (if zero then 0 else max 0 a.lo) ≤ z
  have h₀ : value 0 ≤ z := by simpa [value] using hz
  split
  · exact h₀
  rw [value_mono.map_max]
  exact max_le h₀ ((ha (ht.1.resolve_left (by assumption))).1.trans hl)

theorem lag_bounds (D : d.Ready) (E : e.Ready) (L : Pair d.arc s) (R : Pair s e.arc) :
    LagBounds (lagBox d.core e.core) s.lagData := by
  have a := lag_values D.valid D.core
  have b := lag_values E.valid E.core
  refine ⟨lag_span a.w b.w ?_ ?_ ?_, lag_span a.J b.J ?_ ?_ ?_, lag_span a.M b.M ?_ ?_ ?_,
    lag_span a.ww b.ww ?_ ?_ ?_, lag_span a.JJ b.JJ ?_ ?_ ?_, lag_span a.MM b.MM ?_ ?_ ?_⟩
  all_goals
    first
    | exact L.right.moment_nonneg _ _ _
    | exact L.moment_le _ _ _
    | exact R.moment_le _ _ _

end ProphetSeparation.Calibration.Grid
