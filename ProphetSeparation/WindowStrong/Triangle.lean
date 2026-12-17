module

public import ProphetSeparation.WindowStrong.Premium
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Integrating a triangular lower bound on the charge

The triangle can rise to the crossing from the left or fall away to
the right. Its area is integrated with a fixed positive scale, allowing
the price estimates to be used without division by a survival probability.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong.Offer

open Finset

open Date Wait
open Set (Icc Ico Ioo)

variable {n : ℕ} {p : Offer n} {z t : ℝ}

variable (p)

/-- The lower bound grows from the left endpoint when `up` is true. -/
def ramp (up : Bool) (l r t : ℝ) := if up then t-l else r-t

theorem ramp_cont (up : Bool) (l r : ℝ) : Continuous (ramp up l r) := by
  unfold ramp
  cases up <;> simp <;> fun_prop

theorem ramp_area (up : Bool) (l r : ℝ) :
    (∫ u in l..r, ramp up l r u) = (r-l)^2/2 := by
  cases up
  · simp only [ramp, Bool.false_eq_true, ↓reduceIte]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _), integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [ramp, ↓reduceIte]
  rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem scaled_sides (ht : t ∈ Ico (0:ℝ) 1) {y k : ℝ} (hk : 0 < k)
    (ha : y ≤ k * p.rejected t) (hp : y ≤ k * p.present t) :
    y ≤ k * p.lossAt t := by
  rw [← div_le_iff₀' hk] at ha hp ⊢
  exact p.two_sides ht ha hp

theorem triangle (up : Bool) {l r c k : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hk : 0 < k)
    (he : ∀ t ∈ Ioo l r, c * (0.723 * ramp up l r t) ≤ k * p.lossAt t) :
    c * (0.723*(r-l))^2 ≤ 1.446*k*p.fee := by
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hlr
    ((((ramp_cont up l r).intervalIntegrable _ _).const_mul 0.723).const_mul c)
    (((reg_penalty p.I p.d p.a p.U p.i p.x).int _ _).const_mul k) he
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ramp_area] at hi
  have hb : (∫ u in l..r, p.lossAt u) ≤ p.fee :=
    charge_lower p.I p.d p.a p.i p.x hl hlr hr
  linarith only [hi, mul_le_mul_of_nonneg_left hb hk.le]

theorem stock_nn (ht : t ∈ Ico (0:ℝ) 1) : 0 < p.Z t := Window.stock_pos p.I p.a _ ht

theorem stock_le (ht : t ∈ Ico (0:ℝ) 1) : p.Z t ≤ 1 := Window.stock_le_one p.I p.a _ ht.1 ht.2.le

theorem stock_ge (ht : t ∈ Ico (0:ℝ) 1) : p.F ≤ p.Z t :=
  p.seed.stock_floor _ (Set.Ico_subset_Icc_self ht)

theorem gone_nn (ht : 0 ≤ t) : 0 ≤ p.D t := (gone_mem p.I p.a p.j ht).1

theorem gone_mono (hst : z ≤ t) : p.D z ≤ p.D t := sub_nonneg.mp (gone_diff p.I p.a p.j hst).1

theorem stock_anti (hz : z ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (hst : z ≤ t) :
    p.Z t ≤ p.Z z := Window.stock_antiOn p.I p.a p.O
      (Set.Ico_subset_Icc_self hz) (Set.Ico_subset_Icc_self ht) hst

theorem gone_limit (hz : z ∈ Ico (0:ℝ) 1) : 0 < p.S z ∧ p.S z ≤ 1 :=
  ⟨survive_pos p.I p.a p.j hz, (survive_mem p.I p.a p.j hz.1).2⟩

theorem B_anti (hz : z ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (hst : z ≤ t) :
    p.B t ≤ p.B z := live_anti p.I p.d p.a p.tight.rate p.O hz ht hst

theorem P_anti (hz : z ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (hst : z ≤ t) :
    p.P t ≤ p.P z := price_anti p.I p.d p.a p.tight.rate p.O {p.j} hz ht hst

theorem P_drop (hz : 0 ≤ z) (ht : t < 1) (hst : z ≤ t) :
    (1-z)*(p.P z-p.P t) ≤ 0.723*(t-z) :=
  p.tight.price_drop p.a (disjoint_singleton_right.mpr (notMem_erase _ _)) hz hst ht

theorem B_drop (hz : 0 ≤ z) (ht : t < 1) (hst : z ≤ t) :
    (1-z)*(p.B z-p.B t) ≤ 0.723*(t-z) :=
  p.tight.live_drop p.a p.O hz hst ht

end ProphetSeparation.WindowStrong.Offer
