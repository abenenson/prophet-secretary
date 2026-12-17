module

public import ProphetSeparation.WindowStrong.Coefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Protecting the named label

The rule uses one suffix for the named label. Every other label triggers
only at high-score types, with probability equal to the winning score.
Small rival mass forces a positive mass of moderate rivals.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n)


open Date Wait
open Window (mean_mul mean_mul_right stock_sub stock_erase stock_le_one)

variable (w : Selector n) (j : Fin n)

/-- Constant trigger probability on rivals. -/
def lottery (i : Fin n) (x : ℝ) := choiceProb I w i x * high I w i x

/-- Reserve a suffix of length `s` for label `j`. -/
def protect (s : ℝ) : Rule n where
  accept i v := if i = j then (windows (fun _ _ ↦ s)).accept i v
    else fun _ ↦ lottery I w i v
  bounds i v t := by
    split
    · exact (windows (fun _ _ ↦ s)).bounds i v t
    exact ⟨mul_nonneg (choiceProb_mem I w i v).1 (high_mem i v).1,
      (mul_le_of_le_one_right (choiceProb_mem I w i v).1
        (high_mem (I := I) (w := w) i v).2).trans (choiceProb_mem I w i v).2⟩
  measurable i v := by
    split
    · exact (windows (fun _ _ ↦ s)).measurable i v
    · exact measurable_const
  right i v t := by
    split
    · exact (windows (fun _ _ ↦ s)).right i v t
    · exact continuousWithinAt_const

variable {s t : ℝ}

theorem rival_survival (s : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    1-rivals I w j*t ≤ stock I (protect I w j s) (univ.erase j) t := by
  suffices ∀ U : Finset (Fin n), j ∉ U →
      1-(∑ i ∈ U, (I i).mean (lottery I w i))*t ≤ stock I (protect I w j s) U t from
    this (univ.erase j) (notMem_erase _ _)
  intro U
  induction U using Finset.induction_on with
  | empty => simp [stock]
  | @insert i U hi ih =>
    intro hj
    have hn : i ≠ j := fun h ↦ hj (h ▸ mem_insert_self _ _)
    have he : survive I (protect I w j s) i t = 1 - t*(I i).mean (lottery I w i) := by
      simp [survive, protect, hn, mean_mul]
    have hp := mul_nonneg (sub_nonneg.mpr (survive_mem I (protect I w j s) i ht.1).2)
      (sub_nonneg.mpr (stock_le_one I (protect I w j s) U ht.1 ht.2))
    rw [he] at hp
    rw [sum_insert hi, stock, prod_insert hi, ← stock, he]
    linarith only [hp, ih (fun h ↦ hj (mem_insert_of_mem h))]

theorem self_survival (hs : s ≤ 1) (ht : 0 ≤ t) :
    survive I (protect I w j s) j t = 1-max (s-(1-t)) 0 := by
  have he : survive I (protect I w j s) j t = survive I (windows (fun _ _ ↦ s)) j t := by
    simp only [survive, protect, ite_true]
  rw [he, windows_survive I _ (fun _ _ ↦ hs) j ht, Clock.survival, mean_const]

theorem protect_wait (hq : rivals I w j ∈ Icc (0:ℝ) 0.06) :
    0.72785 ≤ wait I (protect I w j (suffix (rivals I w j))) := by
  let q := rivals I w j
  let s := suffix q
  let a := protect I w j s
  refine (rival_coeff hq).trans (intervalIntegral.integral_mono_on zero_le_one
    ((combined_cont q s).intervalIntegrable _ _) ((cont_stock I a univ).intervalIntegrable _ _)
    (fun t ht ↦ ?_))
  change _ ≤ stock I a univ t
  rw [combined, ← stock_erase I a univ (mem_univ j), mul_comm (survive I a j t)]
  have he := self_survival I w j (suffix_mem hq).2 ht.1
  rw [← he]
  exact mul_le_mul_of_nonneg_right (rival_survival I w j s ht)
    ((sub_nonneg.mpr ht.2).trans (survive_mem I a j ht.1).1)

theorem protect_self (hq : rivals I w j ∈ Icc (0:ℝ) 0.06) (x : ℝ) :
    0.728*(1-rivals I w j) ≤ select I (protect I w j (suffix (rivals I w j))) j x := by
  let s := suffix (rivals I w j)
  let a := protect I w j s
  have hs : s ∈ Icc (0:ℝ) 1 := suffix_mem hq
  have hl := sub_nonneg.mpr hs.2
  have hu := sub_le_self (1:ℝ) hs.1
  refine (named_coeff hq).trans (le_trans ?_ (intervalIntegral.integral_mono_interval hl hu le_rfl
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      (Window.pick_mem I a j x (Set.Ioc_subset_Icc_self ht)).1)
    ((Window.reg_pick I a j x).int 0 1)))
  refine intervalIntegral.integral_mono_on_of_le_Ioo hu
    ((intervalIntegrable_const).sub ((continuous_id'.intervalIntegrable _ _).const_mul _))
    ((Window.reg_pick I a j x).int _ _) fun t ht ↦ ?_
  change _ ≤ Window.pick I a j x t
  have hn : ¬ t < 1-s := not_lt.mpr ht.1.le
  have he : a.accept j x t = 1 := by simp [a, protect, windows, hn]
  rw [Window.pick, he, one_mul]
  exact rival_survival I w j s ⟨hl.trans ht.1.le, ht.2.le⟩

theorem protect_other (hq : rivals I w j ∈ Icc (0:ℝ) 0.06)
    {i : Fin n} (hi : i ≠ j) (x : ℝ) :
    lottery I w i x * 0.72785 ≤ select I (protect I w j (suffix (rivals I w j))) i x := by
  let a := protect I w j (suffix (rivals I w j))
  have hp : 0 ≤ lottery I w i x := mul_nonneg (choiceProb_mem I w i x).1 (high_mem i x).1
  refine (mul_le_mul_of_nonneg_left (protect_wait I w j hq) hp).trans ?_
  change lottery I w i x * (∫ t in (0:ℝ)..1, stock I a univ t) ≤
    ∫ t in (0:ℝ)..1, Window.pick I a i x t
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((cont_stock I a univ).intervalIntegrable _ _).const_mul _)
    ((Window.reg_pick I a i x).int _ _) fun t ht ↦ ?_
  have he : a.accept i x t = lottery I w i x := by simp [a, protect, hi]
  rw [Window.pick, he]
  exact mul_le_mul_of_nonneg_left (stock_sub I a univ (erase_subset _ _) ht) hp

theorem protect_payment (hq : rivals I w j ∈ Icc (0:ℝ) 0.06) :
    0.728*(1-rivals I w j)*(I j).mean id + 0.72785 * prizes I w j ≤
      payment I (protect I w j (suffix (rivals I w j))) := by
  rw [payment, ← add_sum_erase _ _ (mem_univ j), ← mean_mul, prizes, off, mul_sum]
  refine add_le_add (mean_mono _ fun x hx ↦ ?_) (sum_le_sum fun i hi ↦ ?_)
  · rw [id_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left (protect_self I w j hq x) ((I j).value_nonneg x hx)
  rw [← mean_mul]
  refine mean_mono _ fun x hx ↦ ?_
  have he := mul_le_mul_of_nonneg_left (protect_other I w j hq (mem_erase.mp hi).1 x)
    ((I i).value_nonneg x hx)
  unfold lottery at he
  linarith only [he]

variable {I w} {d ε : ℝ}

/-- The named-label rule excludes an absence of moderate rival types. -/
theorem moderate_rivals (h : WaitTight I d ε) (hw : Window.Ranked w)
    (hr : rivals I w j ≤ 0.06) : 0.005 < off I w j (middle I w 0.003) := by
  by_contra! hm
  have hq : rivals I w j ∈ Icc (0:ℝ) 0.06 := ⟨rivals_nn I w j, hr⟩
  let a := protect I w j (suffix (rivals I w j))
  have hp := (pay_le I d a).trans_lt h.barrier
  rw [pay] at hp
  have hw' := mul_le_mul_of_nonneg_left (protect_wait I w j hq) h.rate
  have he := named_revenue j h w
  have hn : 0 ≤ own I w j := mean_nn (I j) fun x hx ↦
    mul_nonneg (choiceProb_mem I w j x).1 ((I j).value_nonneg x hx)
  norm_num at he
  unfold a at hp
  linarith only [hp, hw', protect_payment I w j hq, he, hn, prize_cover j h hw, hm, hr]

end ProphetSeparation.WindowStrong
