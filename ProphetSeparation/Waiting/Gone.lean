module

public import ProphetSeparation.Waiting.Band
public import ProphetSeparation.Window.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Lower bounds on early rejection mass

A type well below the price at `u` pays for its acceptance before `u`.
Every other type pays for rejection after `u + 0.02`. Combining the
two cases before averaging avoids any auxiliary distribution of types.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date
open Window (active active_mem mean_add mean_sub mean_mul stock_pos)

variable {I d} {ε F s t u : ℝ} {a : Rule n} (i : Fin n) (x : ℝ)

/-- Probability of a past rejection in a date interval, conditional on type. -/
def missed (a : Rule n) (i : Fin n) (x s t : ℝ) := t-s-active a i x s t

theorem missed_mem (hst : s ≤ t) : missed a i x s t ∈ Icc (0:ℝ) (t-s) :=
  ⟨sub_nonneg.mpr (active_mem a i x hst).2, sub_le_self _ (active_mem a i x hst).1⟩

theorem missed_eq (s t : ℝ) :
    missed a i x s t = ∫ u in s..t, 1-a.accept i x u := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((a.reg i x).int _ _),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, missed, active]

theorem mean_missed (I : Instance n) (a : Rule n) (s t : ℝ) :
    (I i).mean (fun x ↦ missed a i x s t) = gone I a i t - gone I a i s := by
  rw [gone, gone, intervalIntegral.integral_interval_sub_left
    ((reg_pass I a i).int _ _) ((reg_pass I a i).int _ _)]
  simp only [missed_eq]
  exact (mean_integral _ _ (fun v _ ↦ (reg_const _).sub (a.reg i v)) _ _).symm

theorem Seed.early_take (h : Seed I d a F) (hd : 0 ≤ d) (hu : u ∈ Icc (0:ℝ) 0.07)
    (hx : x < live I d a (univ.erase i) u - 0.00022) :
    F*0.00022 * active a i x 0 u ≤ charge I d a i x := by
  have hu' : u ∈ Ico (0:ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
  refine le_trans ?_ (charge_lower I d a i x le_rfl hu.1 hu'.2.le)
  rw [active, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hu.1 (((a.reg i x).int _ _).const_mul _)
    ((reg_penalty I d a _ i x).int _ _) fun s hs ↦ ?_
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨hs.1, hs.2.trans_lt hu'.2⟩
  have he := live_anti I d a hd (univ.erase i) hs' hu' hs.2
  refine le_trans ?_ (penalty_take I d a _ i x hs')
  rw [mul_right_comm, mul_assoc]
  exact mul_le_mul (h.stock_floor _ (Set.Ico_subset_Icc_self hs'))
    (mul_le_mul_of_nonneg_left (by linarith only [he, hx]) (a.bounds i x s).1)
    (mul_nonneg (a.bounds i x s).1 (by norm_num)) (stock_pos I a _ hs').le

theorem Seed.late_pass (h : Seed I d a F) (ht : WaitTight I d ε) (hu : u ∈ Icc (0:ℝ) 0.07)
    (hx : live I d a (univ.erase i) u - 0.00022 ≤ x) :
    F*0.00022 * missed a i x (u+0.02) 1 ≤ charge I d a i x := by
  have hl : u+0.02 ∈ Ico (0:ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have he := ht.early_live (univ.erase i) a hu.1 (show u ≤ u+0.02 by linarith)
    (by linarith [hu.2])
  refine le_trans ?_ (charge_lower I d a i x hl.1 hl.2.le le_rfl)
  rw [missed_eq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hl.2.le
    ((((reg_const 1).sub (a.reg i x)).int _ _).const_mul _)
    ((reg_penalty I d a _ i x).int _ _) fun s hs ↦ ?_
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨hl.1.trans hs.1.le, hs.2⟩
  have hd := live_anti I d a ht.rate (univ.erase i) hl hs' hs.1.le
  refine le_trans ?_ (penalty_pass I d a _ i x hs')
  rw [mul_right_comm, mul_assoc]
  have hn := sub_nonneg.mpr (a.bounds i x s).2
  exact mul_le_mul (h.stock_floor _ (Set.Ico_subset_Icc_self hs'))
    (mul_le_mul_of_nonneg_left (by linarith only [he, hx, hd]) hn)
    (mul_nonneg hn (by norm_num)) (stock_pos I a _ hs').le

theorem Seed.compare_missed (h : Seed I d a F) (ht : WaitTight I d ε)
    (hu : u ∈ Icc (0:ℝ) 0.07) :
    F*0.00022 * (u*missed a i x (u+0.02) 1 - missed a i x 0 u) ≤ charge I d a i x := by
  have hl := missed_mem (a := a) i x (show u+0.02 ≤ 1 by linarith [hu.2])
  have hp := mul_nonneg h.pos.le (by norm_num : (0:ℝ) ≤ 0.00022)
  rcases lt_or_ge x (live I d a (univ.erase i) u - 0.00022) with hx | hx
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hp) (h.early_take i x ht.rate hu hx)
    have h1 : missed a i x (u+0.02) 1 ≤ 1 := by linarith [hl.2, hu.1]
    conv_lhs => rhs; rw [missed]
    linarith only [mul_le_of_le_one_right hu.1 h1]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hp) (h.late_pass i x ht hu hx)
  exact (sub_le_self _ (missed_mem i x hu.1).1).trans
    (mul_le_of_le_one_left hl.1 (by linarith [hu.2]))

theorem Seed.rejections (h : Seed I d a F) (ht : WaitTight I d ε)
    (hu : u ∈ Icc (0:ℝ) 0.07) :
    u*(F-0.02) - 0.00000174 ≤ (1+u)*gone I a i u := by
  have he := (mean_mono (I i) fun v _ ↦ h.compare_missed i v ht hu).trans
    ((label_charge I d a i).trans h.cost)
  rw [mean_mul, mean_sub, mean_mul, mean_missed, mean_missed, gone_zero] at he
  have hs : u*(gone I a i 1 - gone I a i (u+0.02)) - (gone I a i u - 0) ≤
      0.00000174 := by
    apply le_of_mul_le_mul_left _ (mul_pos h.pos (by norm_num : (0:ℝ) < 0.00022))
    refine he.trans ?_
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.pos.le h.upper 4) h.pos.le
    norm_num at hp
    linarith only [hp, h.pos]
  have hf := h.gone_floor i (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have hg := (gone_diff I a i (show u ≤ u+0.02 by linarith)).2
  linarith only [hs, mul_le_mul_of_nonneg_left hf hu.1, mul_le_mul_of_nonneg_left hg hu.1]

theorem Seed.gone_start (h : Seed I d a F) (ht : WaitTight I d ε) (hu : 0.0075 ≤ u) :
    0.006*F ≤ gone I a i u := by
  have he := h.rejections i ht (show (0.0075:ℝ) ∈ Set.Icc 0 0.07 by constructor <;> norm_num)
  linarith only [he, h.lower, (gone_diff I a i hu).1]

theorem Seed.gone_mid (h : Seed I d a F) (ht : WaitTight I d ε) (hu : 0.016 ≤ u) :
    0.014*F ≤ gone I a i u := by
  have he := h.rejections i ht (show (0.016:ℝ) ∈ Set.Icc 0 0.07 by constructor <;> norm_num)
  linarith only [he, h.lower, (gone_diff I a i hu).1]

theorem Seed.gone_late (h : Seed I d a F) (ht : WaitTight I d ε) (hu : 0.04 ≤ u) :
    0.034*F ≤ gone I a i u := by
  have he := h.rejections i ht (show (0.04:ℝ) ∈ Set.Icc 0 0.07 by constructor <;> norm_num)
  linarith only [he, h.lower, (gone_diff I a i hu).1]

end ProphetSeparation.Wait
