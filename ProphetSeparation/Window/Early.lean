module

public import ProphetSeparation.Window.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Early rejections on a single regular seed

A label with substantial mass at nonnegligible values must trigger
sometimes near expiry. Its own high-offer contribution is then small.
The price deficit implies that many of its values are below the initial
continuation, so the label must also have early rejections.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (i : Fin n)

/-- A seed with low costs, substantial survival, and small final payment. -/
structure Selected : Prop where
  good : Good I a
  survives : 0.1 ≤ stock I a univ 1
  tail : tailPay I a univ deadline ≤ 1 / 10^10

def cutoff := value I (univ.erase i) - 1 / 10^11

theorem final_trigger (h : Selected I a) (hi : 0.0001 ≤ rate I 0.0001 i) :
    1 / (2 * 10^17) ≤ 1 - survive I a i 1 := by
  have hv (v : ℝ) : duration * hit 0.0001 v ≤ active a i v 0 1 + 10^6 * charge I a i v := by
    rw [hit]
    split
    · rename_i hg
      have hd := deadline_price I a i h.survives (good_regret I a h.good) h.tail
      have hc := pass_cost I a i v h.survives deadline_mem.1 deadline_mem.2.le le_rfl
        (by norm_num : (0 : ℝ) ≤ 0.00001) (by
          intro u hu
          have he := live_anti I a (univ.erase i) (value I) (controlled_value I (univ.erase i)).1 deadline_mem
            ⟨deadline_mem.1.trans hu.1.le, hu.2⟩ hu.1.le
          unfold continuation
          linarith)
      have he := active_sub a i v deadline_mem.1 deadline_mem.2.le le_rfl
      unfold deadline at hc he
      linarith
    · rw [mul_zero]
      exact add_nonneg (active_mem a i v zero_le_one).1
        (mul_nonneg (by norm_num) (charge_nn I a i v))
  have he := mean_mono (I i) (fun v _ ↦ hv v)
  rw [mean_mul, mean_add, mean_active, mean_mul] at he
  have hd := (label_charge I a i).trans (good_regret I a h.good)
  unfold budget at hd
  unfold duration at he
  unfold rate at hi
  linarith

theorem small_premium (h : Selected I a) (hi : 0.0001 ≤ rate I 0.0001 i) :
    premium I i < 0.01 := by
  have hz := extra_lower I a i (t := 1) (u := 1 / (4 * 10^17)) (by norm_num)
    (by norm_num) (by linarith [final_trigger I a i h hi])
  have hu : 1 / (2 * 10^36) ≤ extra I a i := by linarith only [hz, h.survives]
  have he := (mul_le_mul_of_nonneg_left hu (premium_nn I i)).trans
    ((risk_single I a i).trans (good_risk I a h.good))
  unfold budget at he
  linarith

theorem outside_high (ht : Tight I) (h : Selected I a) (hi : 0.0001 ≤ rate I 0.0001 i) :
    0.1 ≤ ∑ j ∈ univ.erase i, premium I j := by
  have he := premium_ge I ht ((Nat.zero_le i.val).trans_lt i.isLt)
  rw [← add_sum_erase _ _ (mem_univ i)] at he
  linarith [small_premium I a i h hi]

theorem cutoff_rate (ht : Tight I) (hr : ∑ j, rate I 0.04 j ≤ 4000)
    (h : Selected I a) : rate I (cutoff I i) i ≤ 0.91 := by
  by_cases hi : 0.0001 ≤ rate I 0.0001 i
  · have hp : 1/10^8 ≤ stock I a univ 0.0001 :=
      le_trans (by norm_num) (survival_lower I a h.survives _ (by norm_num))
    have hv (v : ℝ) : (1-0.0001) * hit (cutoff I i) v ≤
        active a i v 0 1 + 10^12 * charge I a i v := by
      rw [hit]
      split
      · rename_i hg
        have hc := pass_cost I a i v h.survives (s := 0.0001) (t := 1)
          (by norm_num) (by norm_num) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 10^11) (by
            intro u hu
            have he := deficit I a ht hr h.good hp i (outside_high I a i ht h hi) hu.1.le hu.2
            unfold continuation
            unfold cutoff at hg
            linarith)
        linarith [active_sub a i v (s := 0.0001) (by norm_num) (by norm_num) le_rfl]
      · rw [mul_zero]
        exact add_nonneg (active_mem a i v zero_le_one).1
          (mul_nonneg (by norm_num) (charge_nn I a i v))
    have he := mean_mono (I i) (fun v _ ↦ hv v)
    rw [mean_mul, mean_add, mean_active, mean_mul] at he
    have hd := (label_charge I a i).trans (good_regret I a h.good)
    have hs := survival_lower I a h.survives {i} (t := 1) (by norm_num)
    rw [stock, prod_singleton] at hs
    unfold budget at hd
    unfold rate
    linarith only [he, hd, hs]
  have hc : 0.0001 ≤ cutoff I i := by unfold cutoff; linarith [outside I ht i]
  refine le_trans (b := rate I 0.0001 i) ?_ (by linarith)
  refine mean_mono _ fun v _ ↦ ?_
  unfold hit
  split_ifs <;> linarith

theorem early_rejection (ht : Tight I) (hr : ∑ j, rate I 0.04 j ≤ 4000)
    (h : Selected I a) : 1 / 10^14 ≤ gone I a i early := by
  have he : early ∈ Set.Ico (0 : ℝ) 1 := band_mem ⟨le_rfl, early_le⟩
  have hv (v : ℝ) : active a i v 0 early ≤
      early * hit (cutoff I i) v + 10^13 * charge I a i v := by
    rw [hit]
    split
    · linarith [(active_mem a i v he.1).2, charge_nn I a i v]
    · rename_i hg
      have hc := take_cost I a i v h.survives le_rfl he.1 he.2.le
        (by norm_num : (0:ℝ) ≤ 1/10^12) (by
          intro u hu
          have hi := initial_price I a i ht ⟨hu.1.le, hu.2.trans he.2⟩
          have hlt := hu.2
          unfold early at hlt
          unfold cutoff at hg
          linarith)
      linarith
  have hh := mean_mono (I i) (fun v _ ↦ hv v)
  rw [mean_active, survive_eq, mean_add, mean_mul, mean_mul] at hh
  have hd := (label_charge I a i).trans (good_regret I a h.good)
  have hc := cutoff_rate I a i ht hr h
  unfold budget at hd
  unfold rate at hc
  unfold early at hh ⊢
  linarith only [hh, hd, hc]

theorem prepare (ht : Tight I) (hr : ∑ j, rate I 0.04 j ≤ 4000)
    (h : Selected I a) : Prepared I a := by
  exact ⟨h.survives, good_regret I a h.good, h.tail, fun j ↦ early_rejection I a j ht hr h⟩

end ProphetSeparation.Window
