module

public import ProphetSeparation.Calibration.Taylor
import ProphetSeparation.Calibration.ShapeSum
import ProphetSeparation.Calibration.QuadraticData
import ProphetSeparation.Calibration.QuadraticData1
import ProphetSeparation.Calibration.QuadraticData2
import ProphetSeparation.Calibration.QuadraticData3
import ProphetSeparation.Calibration.QuadraticData4
import ProphetSeparation.Calibration.QuadraticData5
import ProphetSeparation.Calibration.QuadraticData6
import ProphetSeparation.Calibration.QuadraticData7
import ProphetSeparation.Calibration.QuadraticData8
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring

/-!
# From the integer Taylor tests to a quadratic bound

Each interval supplies a lower polynomial for every feasible value
of the scaled terminal hazard. A nonnegative linear factor or a
nonpositive discriminant suffices.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Quadratic

/-- Upper bound on the second moment term after the covariance estimate. -/
def offset (j r : ℝ) : ℝ := (j ^ 3 / 2 - (r - j ^ 2) / (261 / 100)) / r

/-- Minimum comparison moment used on a whole interval. -/
def reference (a k : ℝ) : ℝ := a * (1 + k * a / 2)

private theorem from_batch {i n : ℕ} (h : batch (n * 205) 205 = true) (he : i / 205 = n) :
    test i = true := by
  have ht := Shape.every_spec (f := fun u ↦ test (n * 205 + u)) h (i - n * 205) (by omega)
  rwa [Nat.add_sub_of_le (by omega : n * 205 ≤ i)] at ht

set_option maxHeartbeats 1200000 in
theorem checked {i : ℕ} (hi : i < 9225) : test i = true := by
  have hu : i / 205 < 45 := by omega
  interval_cases he : i / 205
  · exact from_batch (n := 0) checked0 he
  · exact from_batch (n := 1) checked1 he
  · exact from_batch (n := 2) checked2 he
  · exact from_batch (n := 3) checked3 he
  · exact from_batch (n := 4) checked4 he
  · exact from_batch (n := 5) checked5 he
  · exact from_batch (n := 6) checked6 he
  · exact from_batch (n := 7) checked7 he
  · exact from_batch (n := 8) checked8 he
  · exact from_batch (n := 9) checked9 he
  · exact from_batch (n := 10) checked10 he
  · exact from_batch (n := 11) checked11 he
  · exact from_batch (n := 12) checked12 he
  · exact from_batch (n := 13) checked13 he
  · exact from_batch (n := 14) checked14 he
  · exact from_batch (n := 15) checked15 he
  · exact from_batch (n := 16) checked16 he
  · exact from_batch (n := 17) checked17 he
  · exact from_batch (n := 18) checked18 he
  · exact from_batch (n := 19) checked19 he
  · exact from_batch (n := 20) checked20 he
  · exact from_batch (n := 21) checked21 he
  · exact from_batch (n := 22) checked22 he
  · exact from_batch (n := 23) checked23 he
  · exact from_batch (n := 24) checked24 he
  · exact from_batch (n := 25) checked25 he
  · exact from_batch (n := 26) checked26 he
  · exact from_batch (n := 27) checked27 he
  · exact from_batch (n := 28) checked28 he
  · exact from_batch (n := 29) checked29 he
  · exact from_batch (n := 30) checked30 he
  · exact from_batch (n := 31) checked31 he
  · exact from_batch (n := 32) checked32 he
  · exact from_batch (n := 33) checked33 he
  · exact from_batch (n := 34) checked34 he
  · exact from_batch (n := 35) checked35 he
  · exact from_batch (n := 36) checked36 he
  · exact from_batch (n := 37) checked37 he
  · exact from_batch (n := 38) checked38 he
  · exact from_batch (n := 39) checked39 he
  · exact from_batch (n := 40) checked40 he
  · exact from_batch (n := 41) checked41 he
  · exact from_batch (n := 42) checked42 he
  · exact from_batch (n := 43) checked43 he
  · exact from_batch (n := 44) checked44 he

theorem quadratic_nonneg {x a b c : ℝ} (hx : 0 ≤ x) (hu : x ≤ 261 / 100)
    (ha : 0 ≤ a) (h : (0 ≤ b ∧ 0 ≤ b + 261 / 100 * c) ∨
      (0 < c ∧ b ^ 2 ≤ 4 * a * c)) :
    0 ≤ a + b * x + c * x ^ 2 := by
  rcases h with ⟨hb, hc⟩ | ⟨hc, hd⟩
  · have ht : 0 ≤ b + x * c := by
      rcases le_total 0 c with h | h
      · positivity
      · linarith only [hc, mul_le_mul_of_nonpos_right hu h]
    linarith only [ha, mul_nonneg hx ht]
  · apply nonneg_of_mul_nonneg_left _ hc
    linarith only [hd, sq_nonneg (b + 2 * c * x)]

/-- The lower polynomial and its two coefficient signs in real arithmetic. -/
theorem lower_poly {i : ℕ} (hi' : i < 9225) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 261 / 100) :
    let a := lo i
    let b := hi i
    let r := reference a (node i)
    let M := offset b r
    0 ≤ M ∧ 0 ≤ 2 * r - a * (a - 1) / (61 / 100 * (261 / 100)) ∧
    0 ≤ a + 2 * a ^ 2 * x + a ^ 3 * x ^ 2 -
      M * (1 + (1 + 2 * r + b * (b - 1) / (61 / 100)) * x +
        (2 * r - a * (a - 1) / (61 / 100 * (261 / 100))) * x ^ 2) := by
  have h := checked hi'
  simp only [test, limit, floorL, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨⟨⟨u, v⟩, w⟩, t⟩
  have hM := of_decide_eq_true u
  have hr := of_decide_eq_true v
  have h₀ := of_decide_eq_true w
  have h' := t.imp (And.imp of_decide_eq_true of_decide_eq_true)
    (And.imp of_decide_eq_true of_decide_eq_true)
  rify at hM hr h₀ h'
  have hq := quadratic_nonneg hx hu h₀ h'
  simp -zeta only [hi, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  intro a b r M
  refine ⟨hM, hr, ?_⟩
  change 0 ≤ a - M + (2 * a ^ 2 - M * (1 + 2 * r + b * (b - 1) / (61 / 100))) * x +
    (a ^ 3 - M * (2 * r - a * (a - 1) / (61 / 100 * (261 / 100)))) * x ^ 2 at hq
  linarith only [hq]

end ProphetSeparation.Calibration.Quadratic
