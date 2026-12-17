module

public import ProphetSeparation.Date.Bins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Realizing independent bins by uniform dates

A table with `m` slots gives a right-continuous date rule. Each label's
survival through the upper endpoint of a slot is exactly the compatible
bin count divided by `m`. Earlier in the slot survival can only be higher.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (e : FirstEligible n)

/-- Endpoints of equal subintervals of the unit interval. -/
def edge (m r : ℕ) : ℝ := (r : ℝ) / m

/-- Use the given table in a fixed time bin. -/
def slot (r : ℕ) : Rule n :=
  fixed (fun i v ↦ if e r i v then 1 else 0) (by intro i v; split <;> simp)

/-- Place each label in the bin containing its independent date. -/
def slots (m : ℕ) : ℕ → Rule n
  | 0 => slot e 0
  | k + 1 => switch (edge m (k + 1)) (slots m k) (slot e (k + 1))

variable {m r k : ℕ} {t : ℝ}

theorem edge_mono (m : ℕ) : Monotone (edge m) := by
  exact fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem slots_apply (hr : r ≤ k) (ht : t ∈ Ioo (edge m r) (edge m (r+1))) (i : Fin n)
    (v : ℝ) : (slots e m k).accept i v t = if e r i v then 1 else 0 := by
  induction k with
  | zero =>
    have : r = 0 := by omega
    subst r
    rfl
  | succ k ih =>
    rw [slots]
    rcases hr.eq_or_lt with rfl | h
    · exact ite_eq_right (not_lt.mpr ht.1.le)
    · have he : t < edge m (k+1) := ht.2.trans_le (edge_mono m h)
      exact (ite_eq_left he).trans (ih (by omega))

theorem pass_slot (hr : r < m) (ht : t ∈ Ioo (edge m r) (edge m (r+1))) (i : Fin n) :
    pass I (slots e m m) i t = decline I e r i := by
  unfold pass decline Barrier.pass
  apply congrArg (I i).mean
  funext v
  rw [slots_apply _ hr.le ht]
  split <;> norm_num

theorem price_slot (hr : r < m) (ht : t ∈ Ioo (edge m r) (edge m (r+1))) (i : Fin n) :
    price I (slots e m m) i t = cash I e r i := by
  unfold price cash Barrier.act
  apply congrArg (I i).mean
  funext v
  rw [slots_apply _ hr.le ht]
  split <;> norm_num

theorem edge_length (m r : ℕ) : edge m (r+1) - edge m r = 1 / m := by
  unfold edge
  push_cast
  ring

theorem slot_survival (hr : r < m) (i : Fin n) :
    free I e m 0 r i = m * survive I (slots e m m) i (edge m (r+1)) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h (k : ℕ) (hk : k < r + 1) :
      (∫ t in edge m k..edge m (k+1), pass I (slots e m m) i t) =
        1 / m * decline I e k i := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (edge_mono m k.le_succ)
      (g := fun _ ↦ decline I e k i) (fun _ ht ↦ pass_slot I e (by omega) ht i),
      intervalIntegral.integral_const, edge_length, smul_eq_mul]
  have he := intervalIntegral.sum_integral_adjacent_intervals (a := edge m) (n := r+1)
    (fun _ _ ↦ (reg_pass I (slots e m m) i).int _ _)
  rw [sum_congr rfl (fun k hk ↦ h k (mem_range.mp hk)), ← mul_sum,
    show edge m 0 = 0 by simp [edge]] at he
  rw [survive_eq, gone, ← he]
  simp only [free, edge, Nat.zero_add]
  field_simp

theorem slot_payment (hn : 0 < n) (hr : r < m) :
    term univ (cash I e (0+r)) (free I e m 0 r) ≤
      (m : ℝ)^n * ∫ t in edge m r..edge m (r+1), density I (slots e m m) univ t := by
  let a := slots e m m
  let y := edge m (r+1)
  let b := ∑ i, cash I e r i * stock I a (univ.erase i) y
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have he : term univ (cash I e (0+r)) (free I e m 0 r) = (m : ℝ)^(n-1) * b := by
    unfold term b stock a y
    rw [mul_sum, Nat.zero_add]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [slot_survival I e hr, prod_mul_distrib, prod_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    ring
  have hb : (1 / m : ℝ) * b ≤ ∫ t in edge m r..y, density I a univ t := by
    have hd : edge m r ≤ y := edge_mono m r.le_succ
    have hint := intervalIntegral.integral_mono_on_of_le_Ioo hd
      (intervalIntegrable_const (c := b)) ((reg_density I a univ).int _ _) (by
        intro u hu
        refine sum_le_sum fun i _ ↦ ?_
        rw [show price I a i u = cash I e r i from price_slot I e hr hu i]
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (cash_nn _ _ _ _)
        · exact fun j _ ↦ (mul_nonneg_iff_of_pos_left hm).mp
            ((slot_survival I e hr j) ▸ free_nn I e hr 0 j)
        · exact fun j _ ↦ survive_anti I a j hu.2.le)
    rw [intervalIntegral.integral_const, smul_eq_mul, edge_length] at hint
    exact hint
  rw [he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (pow_nonneg hm.le n))
  rw [pow_sub₀ _ hm.ne' (show 1 ≤ n from hn), pow_one, one_div, mul_assoc]

/-- Independent bin assignments lose no payment counted by `binSum`. -/
theorem binSum_le_payment (hn : 0 < n) (hm : 0 < m) :
    binSum I e univ m 0 ≤ (m : ℝ)^n * payment I (slots e m m) := by
  have he := intervalIntegral.sum_integral_adjacent_intervals (a := edge m) (n := m)
    (fun _ _ ↦ (reg_density I (slots e m m) univ).int _ _)
  rw [show edge m 0 = 0 by simp [edge],
    show edge m m = 1 by simp [edge, hm.ne']] at he
  rw [payment_eq, ← he, mul_sum]
  exact sum_le_sum fun _ hr ↦ slot_payment I e hn (mem_range.mp hr)

end ProphetSeparation.Date
