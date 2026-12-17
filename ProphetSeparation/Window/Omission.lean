module

public import ProphetSeparation.Window.Loss
public import ProphetSeparation.Date.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Histories with specified rejections

Split off a label that either already arrived and was declined, or
is present among the remaining labels. The latter family's adaptive
value dominates its continuation payment. The former family's regret,
weighted by its probability, is therefore bounded by total regret.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date Clock
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n)
variable {U : Finset (Fin n)} {j : Fin n} {t : ℝ}

theorem past_nn (S : Finset (Fin n)) (ht : 0 ≤ t) : 0 ≤ past I a S t := by
  exact prod_nonneg fun i _ ↦ (gone_mem I a i ht).1

theorem aggregate_insert (hj : j ∉ U) (W : Finset (Fin n) → ℝ → ℝ) (t : ℝ) :
    aggregate I a (insert j U) W t =
      gone I a j t * aggregate I a U W t +
      aggregate I a U (fun S ↦ W (insert j S)) t := by
  unfold aggregate
  rw [sum_powerset_insert hj, mul_sum]
  congr 1
  · refine sum_congr rfl fun S hS ↦ ?_
    have hs := notMem_mono (mem_powerset.mp hS) hj
    rw [show insert j U \ S = insert j (U \ S) by ext; simp; grind,
      past, prod_insert (by simp [hj]), past, mul_assoc]
  · refine sum_congr rfl fun S hS ↦ ?_
    rw [show insert j U \ insert j S = U \ S by ext; simp; grind]

theorem total_insert (hj : j ∉ U) (f : Finset (Fin n) → ℝ) (t : ℝ) :
    total I a (insert j U) f t =
      gone I a j t * total I a U f t +
      (1-t) * total I a U (fun S ↦ f (insert j S)) t := by
  rw [total_eq, aggregate_insert I a hj, ← total_eq]
  refine congrArg (gone I a j t * total I a U f t + ·) ?_
  rw [total, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  have hs := notMem_mono (mem_powerset.mp hS) hj
  simp only [scaled, card_insert_of_notMem hs, pow_succ, mass]
  ring

theorem future_le (S : Finset (Fin n)) (ht : t ≤ 1) :
    future I a S t ≤ scaled (value I) S t := by
  rcases ht.eq_or_lt with rfl | h
  · rw [future_one]
    exact mul_nonneg (pow_nonneg (by norm_num) _) (value_nn I S)
  obtain ⟨e, he⟩ := ordered_le_run I a S.card ({()} : Finset Unit) (fun _ ↦ S)
    (fun _ ↦ 1) 0 t h (by simp)
  have hb := play_le_bellman I (first e) S.card S []
  rw [play_eq_run, List.length_nil] at hb
  simp only [sum_singleton, one_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left hb (pow_nonneg (sub_nonneg.mpr h.le) _))

theorem present_bound (hj : j ∉ U) (ht : t ∈ Icc (0 : ℝ) 1) :
    tailPay I a (insert j U) t - gone I a j t * tailPay I a U t ≤
      (1-t) * total I a U (fun S ↦ value I (insert j S)) t := by
  unfold tailPay
  rw [← future_payment I a _ ht.2, ← future_payment I a _ ht.2,
    aggregate_insert I a hj, add_sub_cancel_left, total, mul_sum]
  refine sum_le_sum fun S hS ↦ ?_
  have h := mul_le_mul_of_nonneg_left (future_le I a (insert j S) ht.2)
    (past_nn I a (U \ S) ht.1)
  refine h.trans_eq ?_
  rw [scaled, card_insert_of_notMem (notMem_mono (mem_powerset.mp hS) hj), pow_succ, mass]
  ring

theorem gap_insert (hj : j ∉ U) (ht : t ∈ Icc (0 : ℝ) 1) :
    gone I a j t * gap I a U t ≤ gap I a (insert j U) t := by
  unfold gap
  rw [total_insert I a hj]
  linarith [present_bound I a hj ht]

theorem gap_erase (hj : j ∈ U) (ht : t ∈ Icc (0 : ℝ) 1) :
    gone I a j t * gap I a (U.erase j) t ≤ gap I a U t := by
  simpa only [insert_erase hj] using gap_insert I a (notMem_erase j U) ht

theorem gap_one (i : Fin n) (ht : t ∈ Icc (0 : ℝ) 1) :
    gone I a i t * gap I a (univ.erase i) t ≤ regret I a := by
  exact (gap_erase I a (mem_univ i) ht).trans (gap_le I a ht)

theorem gap_two {i : Fin n} (hji : j ≠ i) (ht : t ∈ Icc (0 : ℝ) 1) :
    gone I a i t * gone I a j t * gap I a ((univ.erase i).erase j) t ≤ regret I a := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (gap_erase I a (mem_erase.mpr ⟨hji, mem_univ j⟩) ht)
    (gone_mem I a i ht.1).1).trans (gap_one I a i ht)

end ProphetSeparation.Window
