module

public import ProphetSeparation.Calibration.Columns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common price for all ranks

Normalize each column mass by the certified budget and assign any
unused weight to the first column. Neither the proportions nor the chosen
column for the unused weight depend on the rank being priced.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Finset intervalIntegral Slice

/-- Admissible density of the missing speed. -/
structure Saving (d : ℝ → ℝ) : Prop where
  cont : Continuous d
  nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ d z
  cap : areaTo d 1 ≤ budget

/-- Weight in the shared price. -/
def share (d : ℝ → ℝ) (i : ℕ) :=
  portion d i / budget + if i = 0 then 1 - areaTo d 1 / budget else 0

/-- The pointwise mixture of the column prices. -/
def blend (d : ℝ → ℝ) (P : ℕ → ℝ → ℝ) (r : ℝ) :=
  ∑ i ∈ range 128, share d i * P i r

/-- Column prices with a common upper bound on their integral. -/
structure Book (P : ℕ → ℝ → ℝ) (B : ℝ) : Prop where
  cont : ∀ i < 128, Continuous (P i)
  nonneg : ∀ i < 128, ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ P i r
  cost : ∀ i < 128, areaTo (P i) 1 ≤ B

variable {d : ℝ → ℝ} {P : ℕ → ℝ → ℝ} {B r q : ℝ}

namespace Saving

variable (H : Saving d)
include H

theorem lower (i : ℕ) : portion d i / budget ≤ share d i := by
  apply le_add_of_nonneg_right
  split
  · exact sub_nonneg.mpr ((div_le_one budget_pos).mpr H.cap)
  exact le_rfl

theorem weight {i : ℕ} (hi : i < 128) : 0 ≤ share d i :=
  (div_nonneg (portion_nonneg H.nonneg hi) budget_pos.le).trans (H.lower _)

theorem sum : ∑ i ∈ range 128, share d i = 1 := by
  unfold share
  rw [sum_add_distrib, ← Finset.sum_div, portion_sum H.cont]
  simp

theorem blend_nonneg (h : Book P B) (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ blend d P r :=
  sum_nonneg fun i hi ↦ mul_nonneg (H.weight (mem_range.mp hi)) (h.nonneg i (mem_range.mp hi) r hr)

theorem cost (h : Book P B) : areaTo (blend d P) 1 ≤ B := by
  unfold areaTo blend
  rw [integral_finsetSum (f := fun i x ↦ share d i * P i x)
    (fun i hi ↦ ((h.cont _ (mem_range.mp hi)).intervalIntegrable _ _).const_mul _)]
  calc
    _ ≤ ∑ i ∈ range 128, share d i * B := by
      apply sum_le_sum
      intro i hi
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h.cost i (mem_range.mp hi)) (H.weight (mem_range.mp hi))
    _ = B := by rw [← Finset.sum_mul, H.sum, one_mul]

/-- Column bounds at a single rank imply the shared bound, including any unspent budget. -/
theorem pays {f : ℕ → ℝ} (hf : ∀ i < 128, 0 ≤ f i)
    (hp : ∀ i < 128, q + budget * f i ≤ P i r) :
    q + areaTo (bill d f) 1 ≤ blend d P r := by
  rw [bill_area H.cont, show q = ∑ i ∈ range 128, share d i * q by
    rw [← Finset.sum_mul, H.sum, one_mul], ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hu := mem_range.mp hi
  have ha := (div_le_iff₀ budget_pos).mp (H.lower i)
  have hb := mul_le_mul_of_nonneg_left ha (hf i hu)
  have hc := mul_le_mul_of_nonneg_left (hp i hu) (H.weight hu)
  linarith only [hb, hc]

end Saving

theorem Book.continuous (h : Book P B) (d : ℝ → ℝ) : Continuous (blend d P) :=
  continuous_finsetSum _ fun _ hi ↦ continuous_const.mul (h.cont _ (mem_range.mp hi))

end ProphetSeparation.Calibration
