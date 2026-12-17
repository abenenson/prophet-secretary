module

public import ProphetSeparation.Date.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pricing types

A price may identify distinct values of the same label. The pushforward
law sums their masses. A rule on that law pulls back without changing
any survival probability.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n)

/-- Total payoff credited at the indicated prices. -/
def score (v x : Fin n → ℝ → ℝ) : ℝ :=
  ∑ i, (I i).mean fun u ↦ x i u * v i u

theorem select_nn (i : Fin n) (v : ℝ) : 0 ≤ select I a i v := by
  exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
    mul_nonneg (a.bounds i v t).1 (stock_nn I a _ ht)

theorem wait_nn : 0 ≤ wait I a := by
  exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ stock_nn I a _ ht

/-- Nonnegative prices on the types of a finite game. -/
structure Prices (I : Instance n) where
  val : Fin n → ℝ → ℝ
  nn : ∀ i v, v ∈ (I i).support → 0 ≤ val i v

namespace Prices

variable {I} (p : Prices I)

/-- The table after replacing rewards by the indicated prices. -/
def table : Instance n := fun i ↦
  ⟨(I i).support.image (p.val i),
    fun v ↦ ∑ u ∈ (I i).support with p.val i u = v, (I i).mass u,
    by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      exact p.nn i u hu, by
      exact fun _ _ ↦ sum_nonneg fun u hu ↦ (I i).mass_nonneg u (mem_filter.mp hu).1, by
      rw [sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem (p.val i)), Law.total]⟩

theorem mean (i : Fin n) (h : ℝ → ℝ) :
    (p.table i).mean h = (I i).mean fun u ↦ h (p.val i u) := by
  unfold Law.mean table
  dsimp only
  rw [← sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem (p.val i))
    (fun u ↦ (I i).mass u * h (p.val i u))]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun u hu ↦ by rw [(mem_filter.mp hu).2]

theorem benchmark (w : Selector n) : score I p.val (choiceProb I w) ≤ prophet p.table := by
  let f := Function.Embedding.refl (Fin n)
  have he := joint_project p.table I f p.val (fun i _ h ↦ mem_image_of_mem (p.val i) h)
    (fun i h ↦ (p.mean i h).symm) best (fun _ _ ↦ 1)
  simp only [f, Function.Embedding.refl_apply, prod_const_one, mean_const, mul_one] at he
  unfold score prophet
  rw [choice_transfer, ← he]
  refine joint_mono I fun x _ ↦ ?_
  have h := mem_univ (w x)
  rw [ite_eq_left h, best, dite_eq_left ⟨_, h⟩]
  exact le_sup' (fun i ↦ p.val i (x i)) h

/-- Apply the table for new prices to the original values. -/
def pull (e : Rule n) : Rule n :=
  ⟨fun i u ↦ e.accept i (p.val i u), fun i u ↦ e.bounds i (p.val i u),
    fun i u ↦ e.measurable i (p.val i u), fun i u ↦ e.right i (p.val i u)⟩

theorem survival (i : Fin n) (t : ℝ) :
    survive p.table a i t = survive I (p.pull a) i t := by
  rw [survive, p.mean]
  rfl

theorem wait_pull : wait p.table a = wait I (p.pull a) := by
  simp only [wait, p.survival]

theorem payment_pull : payment p.table a = score I p.val (select I (p.pull a)) := by
  simp only [payment, p.mean, score, select, p.survival, pull]
  exact sum_congr rfl fun i _ ↦ congrArg (I i).mean (funext fun _ ↦ mul_comm _ _)

end Prices

end ProphetSeparation.Date
