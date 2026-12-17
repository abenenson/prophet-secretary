module

public import ProphetSeparation.Date.Padding
public import ProphetSeparation.Date.Prices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Valuing time by one additional offer

Add a rare offer at label zero. Its payment is at most its mean times
the expected time before some original label triggers. The prophet
can take the bonus whenever it is positive.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (L : Law)

/-- Add the independent offer as the first *identity*, in the same uniform order. -/
def plus : Instance (n+1) := Fin.cons L I

@[simp] theorem plus_zero : plus I L 0 = L := by
  simp [plus]

@[simp] theorem plus_succ (i : Fin n) : plus I L i.succ = I i := by
  simp [plus]

def miss (v : ℝ) : ℝ := if v = 0 then 1 else 0

theorem rare {J p : ℝ} (hJ : 0 ≤ J) (hp : p ∈ Ioc (0 : ℝ) 1) :
    ∃ L : Law, L.mean id = J ∧ 1 - p ≤ L.mean miss := by
  rcases hJ.eq_or_lt with h | h
  · refine ⟨Upper.sure 0 le_rfl, ?_, ?_⟩
    · simp [Upper.sure, Law.mean, h.symm]
    · simpa [Upper.sure, Law.mean, miss] using hp.1.le
  let r := J / p
  have hr : 0 < r := div_pos h hp.1
  let L : Law := ⟨{r, 0}, fun v ↦ if v = 0 then 1-p else p,
    by simp [hr.le], by simp [hr.ne', hp.1.le, hp.2], by simp [hr.ne']⟩
  refine ⟨L, ?_, ?_⟩
  · simp [Law.mean, L, hr.ne', show p * r = J from mul_div_cancel₀ J hp.1.ne']
  · simp [Law.mean, L, miss]

theorem plus_benchmark (hn : 0 < n) :
    L.mean id + prophet I * L.mean miss ≤ prophet (plus I L) := by
  have hs : univ \ univ.map (Fin.succEmb n) = ({0} : Finset (Fin (n+1))) := by
    ext i
    cases i using Fin.cases <;> simp [Fin.succEmb]
  have he := joint_project I (plus I L) (Fin.succEmb n) (fun _ v ↦ v)
    (by simp) (by simp) best (fun _ ↦ miss)
  simp only [hs, prod_singleton, plus_zero] at he
  have h0 := joint_coord (plus I L) 0 id
  rw [plus_zero] at h0
  rw [prophet, ← he, ← h0, prophet]
  have hadd (J : Instance (n+1)) (f g : (Fin (n+1) → ℝ) → ℝ) :
      joint J f + joint J g = joint J (fun x ↦ f x + g x) := by
    simp only [joint, mul_add, sum_add_distrib]
  rw [hadd]
  refine joint_mono _ fun x _ ↦ ?_
  let i : Fin n := ⟨0, hn⟩
  have h : (univ : Finset (Fin (n+1))).Nonempty := ⟨0, mem_univ _⟩
  rw [best, best, dite_eq_left h, dite_eq_left ⟨i, mem_univ _⟩, id_eq, miss]
  split
  · rename_i hx
    rw [mul_one, hx, zero_add]
    exact sup'_le _ _ fun j _ ↦ le_sup' x (mem_univ j.succ)
  · rw [mul_zero, add_zero]
    exact le_sup' x (mem_univ 0)

variable (a : Rule (n+1))

/-- Ignore the extra offer, using the same date rule on original labels. -/
def drop : Rule n :=
  ⟨fun i ↦ a.accept i.succ, fun i ↦ a.bounds i.succ,
    fun i ↦ a.measurable i.succ, fun i ↦ a.right i.succ⟩

@[simp] theorem survive_succ (i : Fin n) (t : ℝ) :
    survive (plus I L) a i.succ t = survive I (drop a) i t := by
  rw [survive, plus_succ]
  rfl

theorem select_zero (v : ℝ) : select (plus I L) a 0 v ≤ wait I (drop a) := by
  refine intervalIntegral.integral_mono_on zero_le_one
    (((a.reg 0 v).mul (regular_of_continuous (cont_stock (plus I L) a _))).int _ _)
    ((cont_stock I (drop a) univ).intervalIntegrable _ _) fun t ht ↦ ?_
  change a.accept _ _ _ * stock _ _ _ _ ≤ stock I (drop a) univ t
  have h : stock (plus I L) a (univ.erase 0) t = stock I (drop a) univ t := by
    rw [stock, Fin.univ_succ, erase_cons, prod_map]
    simp [stock]
  rw [h]
  exact mul_le_of_le_one_left (stock_nn _ _ _ ht) (a.bounds _ _ _).2

theorem select_succ (i : Fin n) (v : ℝ) :
    select (plus I L) a i.succ v ≤ select I (drop a) i v := by
  refine intervalIntegral.integral_mono_on zero_le_one
    (((a.reg i.succ v).mul (regular_of_continuous (cont_stock (plus I L) a _))).int _ _)
    ((((drop a).reg i v).mul (regular_of_continuous (cont_stock I (drop a) _))).int _ _)
    fun t ht ↦ mul_le_mul_of_nonneg_left ?_ (a.bounds i.succ v t).1
  change stock (plus I L) a _ t ≤ stock I (drop a) _ t
  have h : stock (plus I L) a (univ.erase i.succ) t =
      survive (plus I L) a 0 t * stock I (drop a) (univ.erase i) t := by
    rw [stock, Fin.univ_succ, erase_cons_of_ne _ (Fin.succ_ne_zero i).symm, prod_cons]
    change _ * ∏ j ∈ (univ.map (Fin.succEmb n)).erase (Fin.succEmb n i), _ = _
    rw [← map_erase, prod_map]
    simp [stock]
  rw [h]
  exact mul_le_of_le_one_left (stock_nn _ _ _ ht) (survive_mem _ _ _ ht.1).2

theorem drop_payment :
    payment (plus I L) a ≤ L.mean id * wait I (drop a) + payment I (drop a) := by
  rw [payment, Fin.sum_univ_succ, plus_zero]
  apply add_le_add
  · have h := mean_mono L (f := fun v ↦ v * select (plus I L) a 0 v)
      (g := fun v ↦ v * wait I (drop a)) fun v hv ↦
        mul_le_mul_of_nonneg_left (select_zero I L a v) (L.value_nonneg v hv)
    simpa only [Law.mean, sum_mul, id_eq, mul_assoc] using h
  refine sum_le_sum fun i _ ↦ ?_
  rw [plus_succ]
  exact mean_mono _ fun v hv ↦
    mul_le_mul_of_nonneg_left (select_succ I L a i v) ((I i).value_nonneg v hv)

/-- A strict positional guarantee supports every joint price of types and time. -/
theorem support (hn : 0 < n) (w : Selector n) (v : Prices I) {J b : ℝ}
    (hJ : 0 ≤ J) (hb : 0 < b) (hc : b < c_first) :
    ∃ e : Rule n, b * (J + score I v.val (choiceProb I w)) ≤
      J * wait I e + score I v.val (select I e) := by
  obtain ⟨d, hd, hd'⟩ := exists_between hc
  have hd0 := hb.trans hd
  have hp : 1 - b/d ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hd0).mpr hd), sub_le_self _ (div_pos hb hd0).le⟩
  obtain ⟨L, hL, hm⟩ := rare hJ hp
  obtain ⟨e, he⟩ := position_to_date (Nat.succ_pos _) (plus v.table L) hd'
  refine ⟨v.pull (drop e), ?_⟩
  rw [← v.wait_pull, ← v.payment_pull, ← hL]
  refine le_trans ?_ (he.trans (drop_payment v.table L e))
  have h := mul_le_mul_of_nonneg_left (plus_benchmark v.table L hn) hd0.le
  refine le_trans ?_ h
  rw [mul_add, mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right hd.le (hL.symm ▸ hJ)) ?_
  have hm' : b / d ≤ L.mean miss := by linarith
  calc
    _ ≤ b * prophet v.table := mul_le_mul_of_nonneg_left (v.benchmark w) hb.le
    _ = d * (prophet v.table * (b/d)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm' (prophet_nn v.table hn)) hd0.le

end ProphetSeparation.Date
