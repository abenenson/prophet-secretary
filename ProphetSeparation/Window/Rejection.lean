module

public import ProphetSeparation.Window.Early
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rejection probability above the cutoff

Outside the first and last ten-thousandths of the horizon, a missed
opportunity either costs regret, has low opportunity density, or comes
from an expensive seed. The latter contribution can be charged linearly
to the seed expense, avoiding a separate measure on exceptional seeds.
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

/-- Density of opportunities declined by the rule. -/
def declineDensity (t : ℝ) :=
  stock I a (univ.erase i) t - pick I a i v t

theorem reg_decline : Regular (declineDensity I a i v) := by
  exact (regular_of_continuous (cont_stock I a _)).sub (reg_pick I a i v)

theorem decline_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    declineDensity I a i v t ≤ 1 := by
  exact (sub_le_self _ (pick_mem I a i v ht).1).trans (stock_le_one I a _ ht.1 ht.2)

theorem decline_total :
    (∫ u in (0 : ℝ)..1, declineDensity I a i v u) = opportunity I a i - select I a i v := by
  unfold declineDensity
  rw [intervalIntegral.integral_sub ((cont_stock I a _).intervalIntegrable _ _)
    ((reg_pick I a i v).int _ _)]
  rfl

theorem decline_bound (ht : Tight I) (hr : ∑ j, rate I 0.04 j ≤ 4000)
    (hh : 0.1 ≤ ∑ j ∈ univ.erase i, premium I j)
    (hv : cutoff I i ≤ v) {t : ℝ} (hu : t ∈ Icc (0.0001:ℝ) 0.9999) :
    declineDensity I a i v t ≤ 0.0001 + 10^66 * expense I a +
      10^11 * penalty I a (univ.erase i) i v t := by
  obtain ⟨hl,hu'⟩ := hu
  have ht' : t ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc := Set.Ico_subset_Icc_self ht'
  have he := expense_nn I a
  have hn := penalty_nn I a (univ.erase i) i v hc
  by_cases hg : Good I a
  · by_cases hs : 0.0001 ≤ stock I a (univ.erase i) t
    · have h₁ : 1/10^8 ≤ stock I a univ 0.0001 := by
        refine le_trans ?_ (stock_antiOn I a univ (by norm_num) hc hl)
        rw [← stock_erase I a univ (mem_univ i)]
        have hm : 0.0001 ≤ survive I a i t := by linarith [(survive_mem I a i ht'.1).1]
        exact le_trans (by norm_num) (mul_le_mul hm hs (by norm_num) (by linarith))
      have h₂ := deficit I a ht hr hg h₁ i hh hl ht'.2
      have h₃ : 1 / 10^11 ≤ v - liveMean I a (univ.erase i) (value I) t := by
        unfold cutoff at hv
        linarith
      have h₄ := mul_le_mul_of_nonneg_left h₃
        (mul_nonneg (stock_pos I a (univ.erase i) ht').le (sub_nonneg.mpr (a.bounds i v t).2))
      unfold declineDensity pick
      linarith only [he, h₄, penalty_pass I a (univ.erase i) i v ht']
    unfold declineDensity
    linarith only [hs, he, hn, (pick_mem I a i v hc).1]
  · unfold Good budget at hg
    linarith only [hg, hn, decline_le I a i v hc]

theorem decline_integral (ht : Tight I) (hr : ∑ j, rate I 0.04 j ≤ 4000)
    (hh : 0.1 ≤ ∑ j ∈ univ.erase i, premium I j)
    (hv : cutoff I i ≤ v) :
    opportunity I a i - select I a i v ≤ 0.0003 + 10^66 * expense I a +
      10^11 * charge I a i v := by
  let f := declineDensity I a i v
  have hf := reg_decline I a i v
  have bound {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hu : t ≤ 1) :
      (∫ u in s..t, f u) ≤ t-s := by
    have he := intervalIntegral.integral_mono_on hst (hf.int _ _) (intervalIntegrable_const (c := 1))
      (fun _ h ↦ decline_le I a i v ⟨hs.trans h.1, h.2.trans hu⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at he
    exact he
  have h₀ := bound (s := 0) (t := 0.0001) le_rfl (by norm_num) (by norm_num)
  have h₁ := bound (s := 0.9999) (t := 1) (by norm_num) (by norm_num) le_rfl
  have h₂ := intervalIntegral.integral_mono_on (by norm_num : (0.0001:ℝ) ≤ 0.9999)
    (hf.int _ _) (intervalIntegrable_const.add (((reg_penalty I a (univ.erase i) i v).int _ _).const_mul _))
    (fun _ h ↦ decline_bound I a i v ht hr hh hv h)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (((reg_penalty I a _ i v).int _ _).const_mul _), intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul] at h₂
  rw [← decline_total, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.int 0 0.9999) (hf.int 0.9999 1), ← intervalIntegral.integral_add_adjacent_intervals
    (hf.int 0 0.0001) (hf.int 0.0001 0.9999)]
  unfold f at h₀ h₁
  linarith only [h₀,h₁,h₂,expense_nn I a,
    charge_lower I a i v (l := 0.0001) (r := 0.9999) (by norm_num) (by norm_num) (by norm_num)]

variable (w : Selector n) (m : Mix (Rule n))

/-- An appreciable missed-opportunity probability forces a per-type loss. -/
theorem costly (ht : Tight I) (hr : ∑ j, rate I 0.04 j ≤ 4000) (h : Credited I w m)
    (hh : 0.1 ≤ ∑ j ∈ univ.erase i, premium I j)
    (hw : choiceProb I w i v ≤ 0.999) (hv : cutoff I i ≤ v) :
    1/10^15 ≤ m.avg (fun e ↦ charge I e i v) := by
  have h₁ := (rejection I i v w m h).trans
    (m.avg_mono (g := fun e ↦ 0.0003 + 10^66 * expense I e + 10^11 * charge I e i v)
      fun e ↦ decline_integral I e i v ht hr hh hv)
  rw [avg_add, avg_add, m.avg_const, m.avg_mul, m.avg_mul] at h₁
  have h₂ := avg_expense I w m h ht
  unfold epsilon at h₂
  have h₃ := mul_le_mul target_lo.le (show (0.001:ℝ) ≤ 1-choiceProb I w i v by linarith)
    (by norm_num) target_pos.le
  linarith only [h₁,h₂,h₃,m.avg_nn (fun e ↦ extra_nn I e i)]

end ProphetSeparation.Window
