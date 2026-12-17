module

public import ProphetSeparation.Window.Expectation
public import ProphetSeparation.Date.Prices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaling a finite instance

Both the full-information stopping problem and its prophet benchmark
are homogeneous in the prices. The pushforward law handles the case
of zero scaling as well.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (r : ℝ) (hr : 0 ≤ r)

/-- Reprice every supported value by the common multiplier. -/
def scale : Prices I :=
  ⟨fun _ v ↦ r*v, fun i v hv ↦ mul_nonneg hr ((I i).value_nonneg v hv)⟩

theorem bellman_scale (k : ℕ) (S : Finset (Fin n)) :
    bellman (scale I r hr).table k S = r * bellman I k S := by
  induction k generalizing S with
  | zero => simp [bellman]
  | succ k ih =>
    rw [bellman, bellman, nextMean, nextMean, ← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Prices.mean, ← mean_mul]
    exact congrArg (I i).mean (funext fun v ↦ by
      rw [ih, mul_max_of_nonneg _ _ hr]
      rfl)

theorem online_scale : online (scale I r hr).table = r * online I := by
  exact bellman_scale I r hr n univ

include hr in
theorem best_scale (x : Fin n → ℝ) : best (fun i ↦ r * x i) = r * best x := by
  unfold best
  split
  · rename_i h
    exact (apply_sup'_eq_sup'_comp (f := x) h (r * ·)
      (fun a b ↦ mul_max_of_nonneg a b hr)).symm
  · rw [mul_zero]

theorem prophet_scale : prophet (scale I r hr).table = r * prophet I := by
  let p := scale I r hr
  let f := Function.Embedding.refl (Fin n)
  have he := joint_project p.table I f p.val (fun i _ h ↦ mem_image_of_mem (p.val i) h)
    (fun i h ↦ (p.mean i h).symm) best (fun _ _ ↦ 1)
  simp only [f, Function.Embedding.refl_apply, prod_const_one, mean_const, mul_one] at he
  change joint p.table best = r * joint I best
  rw [← he]
  simp only [p, scale, joint, best_scale r hr, mul_sum, mul_left_comm r]

end ProphetSeparation.Window
