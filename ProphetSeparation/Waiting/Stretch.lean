module

public import ProphetSeparation.Waiting.Bins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Stretching the optimal continuation

Increasing the waiting rate while using the original decisions earns
at least the rate increment times the original optimal wait. The same
comparison in duration gives a uniform slope early in the game.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


variable {d} {e s t : ℝ} (S : Finset (Fin n))

/-- Evaluate the original stopping decisions with a different waiting rate. -/
theorem rate_change (hd : 0 ≤ d) (e : ℝ) (ht : t ≤ 1) :
    scaledVal I d S (1-t) + (e-d)*waitVol I d S t ≤ scaledVal I e S (1-t) := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    refine backward ht
      (((cont_scaledVal I d S).comp (continuous_const.sub continuous_id')).add
        (continuous_const.mul (cont_wait I d hd S)))
      ((cont_scaledVal I e S).comp (continuous_const.sub continuous_id'))
      (fun u _ ↦ (calendar_deriv I d S u).add ((wait_deriv I d hd S u).const_mul (e-d)))
      (fun u _ ↦ calendar_deriv I e S u)
      (by simp [scaledVal_zero]) fun u hu ↦ ?_
    have hs : (∑ i ∈ S, ((1-u)^(S.card-1) * full I d S i (1-u) +
          (e-d) * (prob I d S i u * waitVol I d (S.erase i) u))) ≤
        ∑ i ∈ S, (1-u)^(S.card-1) * full I e S i (1-u) := by
      refine sum_le_sum fun i hi ↦ ?_
      have he := ih _ (erase_ssubset hi) hu.2.le
      rw [scaledVal, scaledVal, card_erase_of_mem hi] at he
      have hz : full I d S i (1-u) + prob I d S i u *
          (val I e (S.erase i) (1-u) - val I d (S.erase i) (1-u)) ≤ full I e S i (1-u) :=
        change_threshold I d S i u _
      linarith only [mul_le_mul_of_nonneg_left he (prob_mem I d S i u).1,
        mul_le_mul_of_nonneg_left hz (pow_nonneg (sub_nonneg.mpr hu.2.le) (S.card-1))]
    rw [sum_add_distrib, ← mul_sum _ _ (e-d)] at hs
    linarith only [hs]

variable {I} {ε : ℝ}

theorem WaitTight.early_val (h : WaitTight I d ε) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 0.09) : val I d S (1-t) + 0.022*(t-s) ≤ val I d S (1-s) := by
  have hl : 0 < 1-t := by linarith
  let e := d*(1-s)/(1-t)
  have he : e*(1-t) = d*(1-s) := div_mul_cancel₀ _ hl.ne'
  have hde : d ≤ e := (le_div_iff₀ hl).mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hst 1) h.rate)
  have hd : 0.25 ≤ d*(1-t) := by
    linarith only [mul_le_mul h.drift (show 0.91 ≤ 1-t by linarith) (by norm_num) h.rate]
  have hw := h.wait_lower ⟨hl.le, sub_le_self _ (hs.trans hst)⟩ hd S
  rw [sub_sub_cancel] at hw
  have hx := rate_change I S h.rate e (t := t) (by linarith)
  rw [scaledVal, scaledVal, val_eq_of_mul_eq I e d S he] at hx
  have hz : 0.022*(t-s) ≤ (e-d)*(0.0798*(1-t)) := by
    linarith only [he, mul_le_mul_of_nonneg_right h.drift (sub_nonneg.mpr hst), hst]
  apply le_of_mul_le_mul_left _ (pow_pos hl S.card)
  linarith only [hx, mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hde),
    mul_le_mul_of_nonneg_left hz (pow_pos hl S.card).le]

theorem WaitTight.early_live (h : WaitTight I d ε) (a : Date.Rule n)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 0.09) :
    live I d a S t + 0.022*(t-s) ≤ live I d a S s := by
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨hs, by linarith⟩
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨hs.trans hst, by linarith⟩
  rw [live, ← mean_add_const I a _ _ ht']
  refine (Window.live_mono I a S _ (Set.Ico_subset_Icc_self ht')
    (fun U _ ↦ h.early_val U hs hst ht)).trans ?_
  exact posterior_mono I a a _
    (fun _ _ hu ↦ val_mono_set I d (sub_nonneg.mpr hs'.2.le) hu) ht' hs'
    (fun i _ ↦ pending_anti I a i hs' ht' hst)

end ProphetSeparation.Wait
