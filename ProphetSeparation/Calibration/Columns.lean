module

public import ProphetSeparation.Calibration.Invoice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common partition of the missing clock mass

Each column receives the integral of the deficit over its own time
interval. The half-open convention assigns a shared endpoint exactly once.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Finset intervalIntegral
open MeasureTheory (volume)

/-- Endpoints of the deficit columns. -/
def mark (i : ℕ) : ℝ := i / 128

/-- Time column i. -/
def band (i : ℕ) := Ioc (mark i) (mark (i + 1))

/-- Deficit mass in a column. -/
def portion (d : ℝ → ℝ) (i : ℕ) := ∫ z in mark i..mark (i + 1), d z

/-- A common fee multiplied by the deficit, column by column. -/
def bill (d : ℝ → ℝ) (f : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ range 128, (band i).indicator (fun z ↦ f i * d z) x

variable {d : ℝ → ℝ} {f : ℕ → ℝ} {i n : ℕ} {x : ℝ}

theorem mark_mono : Monotone mark :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem band_sub (hi : i < 128) : band i ⊆ Ioc (0 : ℝ) 1 := by
  have h := mark_mono (show i + 1 ≤ 128 from hi)
  rw [show mark 128 = 1 by norm_num [mark]] at h
  exact Set.Ioc_subset_Ioc (show 0 ≤ mark i by unfold mark; positivity) h

theorem band_exists (hx : 0 < x) (hu : x ≤ mark n) : ∃ j < n, x ∈ band j := by
  induction n with
  | zero => simp [mark, hx.not_ge] at hu
  | succ n ih =>
    rcases le_or_gt x (mark n) with h | h
    · obtain ⟨j, hj, hz⟩ := ih h
      exact ⟨j, hj.trans (Nat.lt_succ_self _), hz⟩
    exact ⟨n, Nat.lt_succ_self _, h, hu⟩

theorem bill_eq (hi : i < 128) (hx : x ∈ band i) :
    bill d f x = f i * d x := by
  rw [bill, sum_eq_single_of_mem i (mem_range.mpr hi), indicator_of_mem hx]
  intro j _ hji
  apply indicator_of_notMem
  intro hj
  rcases lt_or_gt_of_ne hji with h | h
  · exact hx.1.not_ge (hj.2.trans (mark_mono h))
  exact hj.1.not_ge (hx.2.trans (mark_mono h))

theorem bill_le_of_columns {b : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (hd : 0 ≤ d x) (hf : ∀ j < 128, x ∈ band j → b ≤ f j) :
    b * d x ≤ bill d f x := by
  obtain ⟨j, hj, hu⟩ := band_exists (n := 128) hx.1 (by norm_num [mark]; exact hx.2)
  rw [bill_eq hj hu]
  exact mul_le_mul_of_nonneg_right (hf j hj hu) hd

theorem portion_sum (hd : Continuous d) : ∑ i ∈ range 128, portion d i = areaTo d 1 := by
  unfold portion
  rw [sum_integral_adjacent_intervals (a := mark) (fun _ _ ↦ hd.intervalIntegrable _ _)]
  norm_num [mark, areaTo]

theorem portion_nonneg (hd : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ d z) (hi : i < 128) :
    0 ≤ portion d i := by
  refine integral_nonneg (mark_mono (Nat.le_succ i)) fun z hz ↦ hd z ⟨?_, ?_⟩
  · exact le_trans (by unfold mark; positivity) hz.1
  have he : mark 128 = 1 := by norm_num [mark]
  exact hz.2.trans ((mark_mono hi).trans_eq he)

theorem part_integrable (hd : Continuous d) (f : ℕ → ℝ) (i : ℕ) (x y : ℝ) :
    IntervalIntegrable ((band i).indicator fun z ↦ f i * d z) volume x y := by
  rw [intervalIntegrable_iff]
  exact ((hd.intervalIntegrable x y).const_mul (f i)).def'.indicator measurableSet_Ioc

theorem bill_integrable (hd : Continuous d) (f : ℕ → ℝ) (x y : ℝ) :
    IntervalIntegrable (bill d f) volume x y := by
  have hi := IntervalIntegrable.sum (range 128) (fun i _ ↦ part_integrable hd f i x y)
  rw [show bill d f = ∑ i ∈ range 128, (band i).indicator (fun z ↦ f i * d z) by
    ext z; rw [Finset.sum_apply]; rfl]
  exact hi

theorem bill_area (hd : Continuous d) (f : ℕ → ℝ) :
    areaTo (bill d f) 1 = ∑ i ∈ range 128, f i * portion d i := by
  unfold areaTo bill
  rw [integral_finsetSum (f := fun i ↦ (band i).indicator (fun z ↦ f i * d z))
    (fun i _ ↦ part_integrable hd f i 0 1)]
  refine sum_congr rfl ?_
  intro i hi
  rw [integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator
    (show MeasurableSet (band i) from measurableSet_Ioc),
    inter_eq_right.mpr (band_sub (mem_range.mp hi)), portion, ← integral_const_mul,
    integral_of_le (mark_mono (Nat.le_succ _))]
  rfl

end ProphetSeparation.Calibration
