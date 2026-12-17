module

public import ProphetSeparation.Window.Deficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating the cost of a wrong action

On a seed with appreciable expiry probability, either action can be
bounded using a one-sided estimate on the conditional price. These
bounds only use the interior of the interval.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (i : Fin n) (v : ℝ) {s t : ℝ}

/-- Total eligibility over an interval of dates. -/
def active (l r : ℝ) := ∫ u in l..r, a.accept i v u

theorem active_mem (hst : s ≤ t) : active a i v s t ∈ Icc 0 (t-s) := by
  refine ⟨intervalIntegral.integral_nonneg hst fun u _ ↦ (a.bounds i v u).1, ?_⟩
  simpa [active] using intervalIntegral.integral_mono_on hst ((a.reg i v).int s t) intervalIntegrable_const
    (fun u _ ↦ (a.bounds i v u).2)

theorem active_sub (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    active a i v s t ≤ active a i v 0 1 := by
  exact intervalIntegral.integral_mono_interval hs hst ht
    (Filter.Eventually.of_forall fun u ↦ (a.bounds i v u).1) ((a.reg i v).int _ _)

theorem mean_active (t : ℝ) :
    (I i).mean (fun u ↦ active a i u 0 t) = 1 - survive I a i t := by
  rw [survive, sub_sub_cancel]
  rfl

def continuation (u : ℝ) := liveMean I a (univ.erase i) (value I) u

theorem initial_price (h : Tight I) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    value I (univ.erase i) - u ≤ continuation I a i u := by
  refine le_trans ?_ (live_ge I a _ _ (controlled_value I _) hu)
  linarith [mul_le_of_le_one_right hu.1 ((value_le I (univ.erase i)).trans
    ((cap I h).trans (by norm_num)))]

theorem take_cost (hp : 0.1 ≤ stock I a univ 1)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u ∈ Ioo s t, c ≤ continuation I a i u - v) :
    0.1 * c * active a i v s t ≤ charge I a i v := by
  refine le_trans ?_ (charge_lower I a i v hs hst ht)
  rw [active, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hst (((a.reg i v).int _ _).const_mul _)
    ((reg_penalty I a _ i v).int _ _) fun u hu ↦ ?_
  have hu' : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.trans hu.1.le, hu.2.trans_le ht⟩
  refine le_trans ?_ (penalty_take I a _ i v hu')
  rw [mul_right_comm, mul_assoc]
  exact mul_le_mul (survival_lower I a hp _ (Set.Ico_subset_Icc_self hu'))
    (mul_le_mul_of_nonneg_left (h u hu) (a.bounds i v u).1)
    (mul_nonneg (a.bounds i v u).1 hc) (stock_pos I a _ hu').le

theorem pass_cost (hp : 0.1 ≤ stock I a univ 1)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u ∈ Ioo s t, c ≤ v - continuation I a i u) :
    0.1 * c * (t-s-active a i v s t) ≤ charge I a i v := by
  refine le_trans ?_ (charge_lower I a i v hs hst ht)
  have he : t-s-active a i v s t = ∫ u in s..t, 1-a.accept i v u := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const ((a.reg i v).int _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, active]
  rw [he, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hst
    ((((reg_const 1).sub (a.reg i v)).int _ _).const_mul _)
    ((reg_penalty I a _ i v).int _ _) fun u hu ↦ ?_
  have hu' : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.trans hu.1.le, hu.2.trans_le ht⟩
  refine le_trans ?_ (penalty_pass I a _ i v hu')
  rw [mul_right_comm, mul_assoc]
  exact mul_le_mul (survival_lower I a hp _ (Set.Ico_subset_Icc_self hu'))
    (mul_le_mul_of_nonneg_left (h u hu) (sub_nonneg.mpr (a.bounds i v u).2))
    (mul_nonneg (sub_nonneg.mpr (a.bounds i v u).2) hc) (stock_pos I a _ hu').le

end ProphetSeparation.Window
