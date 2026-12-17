module

public import ProphetSeparation.Calibration.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments with time-lag powers

In the probability direction the derivatives bring down one or
two factors of the nominal time lag. These integrals increase in
both coordinates, even on the boundary where the prior is zero.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

open Grid

/-- Optional weight by the remaining nominal tariff. -/
def weight (s : Slice) (b : Bool) (x : ℝ) := if b then s.tail costCurve x else 1

/-- Time-lag power times the optional weight. -/
def kernel (s : Slice) (b : Bool) (q : ℕ) (x : ℝ) := s.lag x ^ q * s.weight b x

/-- Reciprocal moment with optional price weight and time-lag power. -/
def moment (s : Slice) (b : Bool) (m q : ℕ) :=
  areaTo (fun z ↦ s.kernel b q z * s.h z ^ m) s.L

variable {s t : Slice} {x : ℝ}

theorem weight_cont (s : Slice) (b : Bool) : Continuous (s.weight b) := by
  cases b
  · exact continuous_const
  exact s.tail_cont cost_cont

theorem kernel_cont (s : Slice) (b : Bool) (q : ℕ) : Continuous (s.kernel b q) :=
  ((continuous_const.sub s.D.T_cont).pow q).mul (s.weight_cont b)

theorem weight_nonneg (b : Bool) (hx : x ≤ s.L) : 0 ≤ s.weight b x := by
  cases b
  · exact zero_le_one
  exact cost_tail_pos hx

theorem lag_nonneg (hx : x ≤ s.L) : 0 ≤ s.lag x := sub_nonneg.mpr (s.D.T_mono hx)

theorem kernel_nonneg (b : Bool) (q : ℕ) (hx : x ≤ s.L) : 0 ≤ s.kernel b q x :=
  mul_nonneg (pow_nonneg (lag_nonneg hx) q) (weight_nonneg b hx)

theorem Earlier.kernel_le (h : Earlier s t) (b : Bool) (q : ℕ) (hx : x ≤ s.L) :
    s.kernel b q x ≤ t.kernel b q x := by
  have ht : s.weight b x ≤ t.weight b x := by
    unfold weight
    split
    · exact h.tail_le x
    exact le_rfl
  unfold kernel
  exact mul_le_mul (pow_le_pow_left₀ (lag_nonneg hx) (h.lag_le x) q)
    ht (weight_nonneg _ hx) (pow_nonneg (lag_nonneg (hx.trans h.time)) _)

theorem Valid.moment_cont (H : s.Valid) (b : Bool) (m q : ℕ) :
    Continuous (fun z ↦ s.kernel b q z * s.h z ^ m) :=
  (s.kernel_cont b q).mul (H.h_cont.pow m)

theorem Valid.moment_nonneg (H : s.Valid) (b : Bool) (m q : ℕ) :
    0 ≤ s.moment b m q :=
  integral_nonneg H.time.1.le fun _ hx ↦
    mul_nonneg (kernel_nonneg b q hx.2) (pow_nonneg (H.h_pos _).le m)

theorem Pair.moment_le (H : Pair s t) (b : Bool) (m q : ℕ) :
    s.moment b m q ≤ t.moment b m q := by
  refine prefix_compare (H.left.moment_cont b m q) (H.right.moment_cont b m q)
    H.left.time.1.le H.time ?_ ?_
  · intro z hz
    exact mul_le_mul (H.toEarlier.kernel_le b q hz.2)
      (pow_le_pow_left₀ (H.left.h_pos _).le (H.point hz.2) m)
      (pow_nonneg (H.left.h_pos _).le _) (kernel_nonneg _ _ (hz.2.trans H.time))
  exact fun _ hz ↦ mul_nonneg (kernel_nonneg _ _ hz.2) (pow_nonneg (H.right.h_pos _).le m)

theorem plain (s : Slice) (m : ℕ) :
    s.moment false m 0 = areaTo (fun z ↦ s.h z ^ m) s.L := by
  simp [moment, kernel, weight]

theorem with_cost (s : Slice) (m : ℕ) :
    s.moment true m 0 = areaTo (fun z ↦ s.h z ^ m * s.tail costCurve z) s.L := by
  simp [moment, kernel, weight, mul_comm]

theorem moment_w (s : Slice) : s.moment false 1 0 = s.w := by simp [plain, w]

theorem moment_J (s : Slice) : s.moment false 2 0 = s.J := s.plain _

theorem moment_K (s : Slice) : s.moment false 3 0 = s.K := s.plain _

theorem moment_fourth (s : Slice) : s.moment false 4 0 = s.fourth := s.plain _

theorem moment_M (s : Slice) : s.moment true 2 0 = s.M costCurve := s.with_cost _

theorem moment_N (s : Slice) : s.moment true 3 0 = s.N costCurve := s.with_cost _

theorem moment_fourthCost (s : Slice) : s.moment true 4 0 = s.fourthCost := s.with_cost _

theorem Valid.lag_step (H : s.Valid) (b : Bool) (m q : ℕ) :
    s.p * s.moment b (m+1) (q+1) = s.moment b (m+1) q - s.moment b m q := by
  have he (z : ℝ) : (1 - s.p * s.lag z) * s.h z = 1 := by
    rw [← level_eq, h]
    exact mul_inv_cancel₀ (s.D.level_pos H.prob.1 H.pos z).ne'
  unfold moment areaTo
  rw [← integral_const_mul, ← integral_sub ((H.moment_cont b (m+1) q).intervalIntegrable _ _)
    ((H.moment_cont b m q).intervalIntegrable _ _)]
  apply integral_congr
  intro z _
  simp only [kernel, pow_succ]
  linarith only [congrArg (fun v ↦ s.lag z ^ q * s.weight b z * s.h z ^ m * v) (he z)]

theorem Valid.lag_bound (H : s.Valid) (b : Bool) (m q : ℕ) :
    s.moment b m q ≤ s.D.T s.L ^ q * s.moment b m 0 := by
  unfold moment areaTo
  rw [← integral_const_mul]
  refine integral_mono_on H.time.1.le ((H.moment_cont b m q).intervalIntegrable _ _)
    (((H.moment_cont b m 0).intervalIntegrable _ _).const_mul _) ?_
  intro z hz
  simp only [kernel, pow_zero, one_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (lag_nonneg hz.2) (sub_le_self _ (s.D.T_nonneg _)) q)
    (weight_nonneg b hz.2)) (pow_nonneg (H.h_pos z).le _)

end ProphetSeparation.Calibration.Slice
