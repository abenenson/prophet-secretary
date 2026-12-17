module

public import ProphetSeparation.Waiting.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bounding the mass of near-threshold offers

If at least eight offers qualify in expectation, waiting until 0.6 and
then taking the first qualifier beats the optimum. The deletion losses are
charged with their actual selection probabilities, uniformly at most 1/7.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date
open Window (mean_mul mean_mul_right stock_zero)

variable (S : Finset (Fin n)) (h : ℝ)

/-- The shifted threshold test in a fixed subgame. -/
def qualifies (i : Fin n) (x : ℝ) : ℝ :=
  if val I d (S.erase i) h - 0.005 ≤ x then 1 else 0

/-- Combined intensity of qualifying offers in this state. -/
def intensity := ∑ i ∈ S, (I i).mean (qualifies I d S h i)

/-- A competing date rule with a common delay, using thresholds computed
in the starting state. -/
def delayed : Rule n :=
  switch 0.6 (fixed (fun _ _ ↦ 0) (by simp))
    (fixed (qualifies I d S h) (by intro i x; unfold qualifies; split <;> simp))

variable (i : Fin n)

theorem trigger_delayed (t : ℝ) :
    trigger I (delayed I d S h) i t =
      if t < 0.6 then 0 else (I i).mean (qualifies I d S h i) := by
  by_cases ht : t < 0.6 <;> simp [trigger, delayed, switch, fixed, ht, mean_const]

theorem qualifies_mem :
    (I i).mean (qualifies I d S h i) ∈ Icc (0 : ℝ) 1 := by
  simpa [trigger_delayed, show ¬ (1:ℝ) < 0.6 by norm_num] using trigger_mem I (delayed I d S h) i 1

theorem delayed_survive {t : ℝ} (ht : 0 ≤ t) :
    survive I (delayed I d S h) i t =
      1 - max (t-0.6) 0 * (I i).mean (qualifies I d S h i) := by
  have he (x : ℝ) : (∫ u in (0:ℝ)..t, (delayed I d S h).accept i x u) =
      max (t-0.6) 0 * qualifies I d S h i x := by
    have hz (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 0.6) :
        (∫ u in (0:ℝ)..s, (delayed I d S h).accept i x u) = 0 := by
      have hz' : (∫ u in (0:ℝ)..s, (delayed I d S h).accept i x u) = ∫ _ in (0:ℝ)..s, (0:ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le hs fun _ hu ↦ ite_eq_left (hu.2.trans_le hs')
      simpa using hz'
    rcases le_total t 0.6 with hs | hs
    · rw [hz t ht hs, max_eq_right (sub_nonpos.mpr hs), zero_mul]
    have hr := (delayed I d S h).reg i x
    rw [← intervalIntegral.integral_add_adjacent_intervals (hr.int 0 0.6) (hr.int _ t),
      hz 0.6 (by norm_num) le_rfl, zero_add, max_eq_left (sub_nonneg.mpr hs)]
    rw [intervalIntegral.integral_congr_Ioo_of_le hs (f := (delayed I d S h).accept i x)
      (g := fun _ ↦ qualifies I d S h i x) (fun _ hu ↦ ite_eq_right (not_lt.mpr hu.1.le)),
      intervalIntegral.integral_const, smul_eq_mul]
  simp only [survive, he, mean_mul]

theorem delayed_wait :
    0.6 ≤ ∫ t in (0:ℝ)..1, stock I (delayed I d S h) S t := by
  have he : (∫ t in (0:ℝ)..0.6, stock I (delayed I d S h) S t) = ∫ _ in (0:ℝ)..0.6, (1:ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht ↦ ?_
    simp [stock, delayed_survive I d S h _ ht.1.le, max_eq_right (sub_nonpos.mpr ht.2.le)]
  have hf := cont_stock I (delayed I d S h) S
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 0.6)
    (hf.intervalIntegrable _ 1), he, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by norm_num)
    fun _ ht ↦ stock_nn I _ S ⟨le_trans (by norm_num) ht.1, ht.2⟩)

theorem delayed_chosen (hi : i ∈ S) (hm : 8 ≤ intensity I d S h) :
    chosen I (delayed I d S h) S i ≤ 1/7 := by
  refine chosen_cap I _ _ _ fun t _ ↦ ?_
  simp only [trigger_delayed]
  split
  · simp
  rw [intensity, ← add_sum_erase _ _ hi] at hm
  linarith only [hm, (qualifies_mem I d S h i).2]

theorem delayed_expiry (hm : 8 ≤ intensity I d S h) :
    stock I (delayed I d S h) S 1 ≤ 1/20 := by
  refine le_trans ?_ (le_trans (Window.exp_bound 3) (by norm_num))
  refine le_trans (b := Real.exp (∑ i ∈ S, -(0.4 * (I i).mean (qualifies I d S h i)))) ?_ ?_
  · rw [Real.exp_sum]
    refine prod_le_prod₀ (fun j _ ↦ (sub_nonneg.mpr le_rfl).trans
      (survive_mem I _ _ zero_le_one).1) fun j _ ↦ ?_
    rw [delayed_survive I d S h j zero_le_one, show max ((1:ℝ)-0.6) 0 = 0.4 by norm_num]
    linarith only [Real.add_one_le_exp (-(0.4 * (I j).mean (qualifies I d S h j)))]
  rw [sum_neg_distrib, ← mul_sum, Real.exp_le_exp]
  unfold intensity at hm
  push_cast
  linarith only [hm]

theorem delayed_price (t : ℝ) :
    trigger I (delayed I d S h) i t * (val I d (S.erase i) h - 0.005) ≤
      Date.price I (delayed I d S h) i t := by
  rw [trigger, ← mean_mul_right]
  refine mean_mono _ fun x _ ↦ ?_
  simp only [delayed, switch, fixed, qualifies]
  split_ifs <;> linarith

variable {I d h} {ε : ℝ}

theorem WaitTight.intensity_lt (ht : WaitTight I d ε) (hh : h ∈ Icc (0:ℝ) 1)
    (hy : 0.2 ≤ d*h) : intensity I d S h < 8 := by
  by_contra! hm
  let a := delayed I d S h
  have hp : ∑ j ∈ S, chosen I a S j * (val I d (S.erase j) h - 0.005) ≤
      ∫ t in (0:ℝ)..1, density I a S t :=
    chosen_reward I a S _ (fun j _ t _ ↦ delayed_price I d S h j t)
  have he : ∑ j ∈ S, chosen I a S j * (val I d S h - val I d (S.erase j) h) ≤
      (1/7) * (val I d S h - d*h) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (drops I d S hh.1) (by norm_num))
    rw [mul_sum]
    exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (delayed_chosen I d S h j hj hm)
      (sub_nonneg.mpr (val_mono_set I d hh.1 (erase_subset _ _)))
  have hv := ht.val_le S hh
  have hz : 0 ≤ val I d S h - 0.005 := by
    unfold val
    linarith only [net_nn I d S h, hy]
  have hu : 1 - 1/20 ≤ ∑ j ∈ S, chosen I a S j := by
    rw [sum_chosen]
    exact sub_le_sub le_rfl (delayed_expiry I d S h hm)
  have hr := mul_le_mul_of_nonneg_right hu hz
  rw [sum_mul] at hr
  simp only [mul_sub, sum_sub_distrib] at hr hp he
  have hw : 0.12 ≤ d*h * (∫ t in (0:ℝ)..1, stock I a S t) :=
    le_trans (by norm_num : (0.12:ℝ) ≤ 0.2*0.6)
      (mul_le_mul hy (delayed_wait I d S h) (by norm_num) (by linarith only [hy]))
  linarith only [hr, hp, he, hv, hw, hy, subset_pay I d a S h]

theorem WaitTight.prob_sum (ht : WaitTight I d ε) {t : ℝ} (hs : t ∈ Icc (0:ℝ) 1)
    (hy : 0.2 ≤ d*(1-t)) : (S.card:ℝ) - 8 ≤ ∑ i ∈ S, prob I d S i t := by
  have he : ∑ _ ∈ S, (1:ℝ) ≤ ∑ i ∈ S, (prob I d S i t +
      (I i).mean (qualifies I d S (1-t) i)) := by
    refine sum_le_sum fun j _ ↦ ?_
    rw [prob, ← Window.mean_add]
    conv_lhs => rw [← mean_const (I j) 1]
    refine mean_mono _ fun x _ ↦ ?_
    unfold decline qualifies
    split_ifs <;> linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at he
  have hb := ht.intensity_lt S ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩ hy
  unfold intensity at hb
  linarith only [he, hb]

end ProphetSeparation.Wait
