module

public import ProphetSeparation.Window.Credits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rejection cost at high offers

An opportunity for the given label arises exactly when none of the
other labels has triggered. Its integrated probability exceeds the
ordinary waiting time by the survival area lost to this label.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (i : Fin n) (v : ℝ)

def opportunity := ∫ t in (0 : ℝ)..1, stock I a (univ.erase i) t

def extra := opportunity I a i - wait I a

def risk := ∑ j, premium I j * extra I a j

def expense := regret I a + risk I a

theorem extra_eq : extra I a i =
    ∫ t in (0 : ℝ)..1, (1 - survive I a i t) * stock I a (univ.erase i) t := by
  unfold extra opportunity
  rw [show wait I a = ∫ t in (0 : ℝ)..1, stock I a univ t from rfl]
  rw [← intervalIntegral.integral_sub
    ((cont_stock I a _).intervalIntegrable _ _) ((cont_stock I a _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change stock I a (univ.erase i) t - stock I a univ t = _
  rw [← stock_erase I a univ (mem_univ i), sub_mul, one_mul]

theorem extra_nn : 0 ≤ extra I a i := by
  rw [extra_eq]
  exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
    mul_nonneg (sub_nonneg.mpr (survive_mem I a i ht.1).2) (stock_nn I a _ ht)

theorem risk_nn : 0 ≤ risk I a := by
  exact sum_nonneg fun j _ ↦ mul_nonneg (premium_nn _ _) (extra_nn I a j)

theorem expense_nn : 0 ≤ expense I a := by
  exact add_nonneg (regret_nn I a) (risk_nn I a)

/-- Integrated rejection against a price known to exceed the continuation. -/
theorem high_charge (ho : online I ≤ 0.7223) :
    0.09 * high v * (opportunity I a i - select I a i v) ≤ charge I a i v := by
  by_cases hv : 0.8 < v
  · let U := univ.erase i
    let f := stock I a U
    have hf : IntervalIntegrable f volume 0 1 := (cont_stock I a U).intervalIntegrable (0 : ℝ) 1
    have hg := (reg_pick I a i v).int 0 1
    have he : opportunity I a i - select I a i v =
        ∫ t in (0 : ℝ)..1, f t - pick I a i v t := (intervalIntegral.integral_sub hf hg).symm
    rw [high, ite_eq_left hv, he, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ((hf.sub hg).const_mul _)
      ((reg_penalty I a U i v).int _ _) fun t ht ↦ ?_
    have ht' : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    refine le_trans ?_ (penalty_pass I a U i v ht')
    have hle : 0.09 * v ≤ v - liveMean I a U (value I) t := by
      linarith [live_le I a U (value I) (controlled_value I U).1 ht', value_le I U]
    have hh := mul_le_mul_of_nonneg_left hle
      (mul_nonneg (stock_pos I a U ht').le (sub_nonneg.mpr (a.bounds i v t).2))
    change 0.09 * v * (stock I a U t - a.accept i v t * stock I a U t) ≤ _
    linarith only [hh]
  · rw [high, ite_eq_right hv, mul_zero, zero_mul]
    exact charge_nn I a i v

variable (w : Selector n) (m : Mix (Rule n))

theorem rejection (h : Credited I w m) :
    target * (1-choiceProb I w i v) + m.avg (fun e ↦ extra I e i) ≤
      m.avg (fun e ↦ opportunity I e i - select I e i v) := by
  unfold extra
  rw [avg_sub, avg_sub, h.eq]
  linarith [h.time]

theorem high_mean (h : Credited I w m) (ho : online I ≤ 0.7223) :
    0.09 * high v * m.avg (fun e ↦ extra I e i) ≤ m.avg (fun e ↦ charge I e i v) := by
  have hv : 0 ≤ high v := by unfold high; split <;> linarith
  have he := (le_add_of_nonneg_left
    (mul_nonneg target_pos.le (sub_nonneg.mpr (choiceProb_mem I w i v).2))).trans
    (rejection I i v w m h)
  refine le_trans (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) hv)) ?_
  rw [← m.avg_mul]
  exact m.avg_mono fun e ↦ high_charge I e i v ho

theorem avg_risk (h : Credited I w m) (ho : online I ≤ 0.7223) :
    0.09 * m.avg (risk I) ≤ m.avg (regret I) := by
  have he : regret I = fun e ↦ amount I (charge I e) := funext fun e ↦ (sum_charge I e).symm
  rw [he, avg_amount]
  unfold risk
  rw [avg_sum, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hh := mean_mono (I j) (f := fun v ↦ 0.09 * high v * m.avg (fun e ↦ extra I e j))
    (g := fun v ↦ m.avg (fun e ↦ charge I e j v)) fun v _ ↦ high_mean I j v w m h ho
  rw [mean_mul_right, mean_mul, mul_assoc] at hh
  rw [m.avg_mul]
  exact hh

theorem avg_expense (h : Credited I w m) (ht : Tight I) :
    m.avg (expense I) ≤ 30 * epsilon := by
  unfold expense
  rw [avg_add]
  have he : 0 < epsilon := by unfold epsilon; positivity
  linarith [avg_risk I w m h (cap I ht), avg_regret I w m h ht]

/-- On an interval of length `u` immediately before `t`, at least `u`
of this label's trigger probability has already accrued if it reaches
`2*u` by `t`. -/
theorem extra_lower {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u)
    (h : 2*u ≤ 1 - survive I a i t) :
    u^2 * stock I a univ t ≤ extra I a i := by
  have hl : 0 ≤ t-u := by linarith [(survive_mem I a i ht.1).1]
  have hr : t-u ≤ t := sub_le_self _ hu
  let f (s : ℝ) := (1-survive I a i s) * stock I a (univ.erase i) s
  have hf : Continuous f :=
    (continuous_const.sub (cont_survive I a i)).mul (cont_stock I a _)
  have hn : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f s :=
    fun s hs ↦ mul_nonneg (sub_nonneg.mpr (survive_mem I a i hs.1.le).2)
      (stock_nn I a _ (Set.Ioc_subset_Icc_self hs))
  have hi := intervalIntegral.integral_mono_interval hl hr ht.2
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hn s hs)
    (hf.intervalIntegrable (μ := volume) _ _)
  rw [extra_eq]
  refine le_trans ?_ hi
  have he := intervalIntegral.integral_mono_on hr
    (intervalIntegrable_const (c := u * stock I a univ t)) (hf.intervalIntegrable (μ := volume) _ _)
    (fun s hs ↦ by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hl.trans hs.1, hs.2.trans ht.2⟩
      have h₁ : u ≤ 1-survive I a i s := by
        rw [survive_eq] at h ⊢
        linarith [(gone_diff I a i hs.2).1, hs.1]
      have h₂ := (stock_antiOn I a univ hs' ht hs.2).trans
        (stock_sub I a univ (subset_univ (univ.erase i)) hs')
      exact mul_le_mul h₁ h₂ (stock_nn I a _ ht) (hu.trans h₁))
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  exact le_trans (le_of_eq (by ring)) he

theorem risk_single : premium I i * extra I a i ≤ risk I a := by
  exact single_le_sum (f := fun j ↦ premium I j * extra I a j)
    (fun j _ ↦ mul_nonneg (premium_nn _ _) (extra_nn _ _ _)) (mem_univ i)

end ProphetSeparation.Window
