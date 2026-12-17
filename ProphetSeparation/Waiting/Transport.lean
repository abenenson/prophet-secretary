module

public import ProphetSeparation.Waiting.Credits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Transporting selection densities between two rules

An acceptance by the comparator gives either a price comparison at
the target, or a charge against the comparator's regret. Integrating this
alternative on a compressed time interval gives a lower bound on the
premium from inserting a label.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date
open Window (pick reg_pick pick_mem avg_sub avg_add avg_mean stock_pos stock_le_one)

variable (a b : Rule n) (j : Fin n) (x : ℝ)

/-- Remaining-time moment of the density of taking this offer. -/
def weightedPick :=
  ∫ u in (0 : ℝ)..1, (1-u) * pick I b j x u

variable {I d a} {F r s t : ℝ} {U : Finset (Fin n)}

theorem pending_dominance (h : F ≤ stock I a univ 1)
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (hc : 1-t ≤ F*(1-s))
    (i : Fin n) : pending I a i t ≤ pending I b i s := by
  refine le_trans ?_ (pending_mem I b i hs).1
  rw [pending, div_le_iff₀ (survive_pos I a i ht), mul_comm]
  exact hc.trans (mul_le_mul_of_nonneg_right (show F ≤ survive I a i t by
    simpa [stock] using stock_floor h {i} (Set.Ico_subset_Icc_self ht))
    (sub_nonneg.mpr hs.2.le))

/-- Compare one acceptance against the absent price on a smaller family. -/
theorem pick_compare (h : F ≤ stock I a univ 1) (hd : 0 ≤ d) (hu : U ⊆ univ.erase j)
    (hs : s ∈ Ico (0 : ℝ) 1) (hst : s ≤ t) (ht : t < 1) (hc : 1-t ≤ F*(1-s)) :
    pick I b j x s * (d*F*(t-s) - gap I d a U t -
        stock I a U t * (x-live I d a U t)) ≤
      penalty I d b (univ.erase j) j x s := by
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨hs.1.trans hst, ht⟩
  have he := posteriorTransport I d a b hd hu hs.1 hst ht (fun i _ ↦ pending_dominance b h hs ht' hc i)
    (stock_floor h U ⟨zero_le_one, le_rfl⟩)
  have hp := penalty_take I d b (univ.erase j) j x hs
  have hl := penalty_nn I d b (univ.erase j) j x (Set.Ico_subset_Icc_self hs)
  have hb := (pick_mem I b j x (Set.Ico_subset_Icc_self hs)).1
  refine le_trans ?_ (mul_le_of_le_one_left hl (stock_le_one I a U ht'.1 ht.le))
  unfold pick at *
  linarith only [mul_le_mul_of_nonneg_left hp (stock_pos I a U ht').le,
    mul_le_mul_of_nonneg_left he hb]

theorem insert_bound (h : F ≤ stock I a univ 1) (hd : 0 ≤ d) (hj : j ∉ U)
    (hs : s ∈ Ico (0 : ℝ) 1) (hst : s ≤ t) (ht : t < 1) (hc : 1-t ≤ F*(1-s))
    {l : ℝ} (hl : 0 ≤ l) (hlt : l ≤ t) :
    d * F * ((t-s) * pick I b j x s) - gap I d a U l -
      penalty I d b (univ.erase j) j x s ≤ insertCost I d a U j x t := by
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨hs.1.trans hst, ht⟩
  have ht'' := Set.Ico_subset_Icc_self ht'
  have he := pick_compare b j x h hd (subset_erase.mpr ⟨subset_univ U, hj⟩) hs hst ht hc
  have hb := pick_mem I b j x (Set.Ico_subset_Icc_self hs)
  have hg := (mul_le_of_le_one_left (gap_nn I d a U ht'') hb.2).trans
    (gap_mono I d a U ⟨hl, hlt.trans ht.le⟩ ht'' hlt)
  have hn : 0 ≤ insertCost I d a U j x t := penalty_nn I d _ U j x ht''
  have hi := (mul_le_mul_of_nonneg_left (insertCost_pass I d a hj x ht') hb.1).trans
    (mul_le_of_le_one_left hn hb.2)
  linarith only [he, hg, hi]

variable (I)

theorem reg_weighted :
    Regular (fun u ↦ (1-u) * pick I b j x u) := by
  exact (regular_of_continuous (continuous_const.sub continuous_id')).mul (reg_pick I b j x)

theorem pick_moment {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    z * select I b j x - z^2/2 ≤ weightedPick I b j x := by
  let f := fun u ↦ z * pick I b j x u - (1-u) * pick I b j x u
  have hf : Regular f := ((reg_const _).mul (reg_pick I b j x)).sub (reg_weighted I b j x)
  have h₁ : (∫ u in (0 : ℝ)..1-z, f u) ≤ 0 := by
    have hz' : (0 : ℝ) = ∫ _ in (0 : ℝ)..1-z, (0 : ℝ) := by simp
    conv_rhs => rw [hz']
    refine intervalIntegral.integral_mono_on (sub_nonneg.mpr hz.2) (hf.int _ _)
      intervalIntegrable_const fun u hu ↦ ?_
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (by linarith [hu.2])
      (pick_mem I b j x ⟨hu.1, by linarith [hu.2, hz.1]⟩).1)
  have h₂ : (∫ u in 1-z..1, f u) ≤ ∫ u in 1-z..1, u - (1-z) := by
    refine intervalIntegral.integral_mono_on (sub_le_self _ hz.1) (hf.int _ _)
      ((continuous_id'.sub continuous_const).intervalIntegrable _ _) fun u hu ↦ ?_
    have hp := pick_mem I b j x ⟨(sub_nonneg.mpr hz.2).trans hu.1, hu.2⟩
    unfold f
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr hu.1) hp.2]
  rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul] at h₂
  have he := intervalIntegral.integral_add_adjacent_intervals (hf.int 0 (1-z)) (hf.int _ 1)
  have he' : (∫ u in (0 : ℝ)..1, f u) = z * select I b j x - weightedPick I b j x := by
    unfold f
    rw [intervalIntegral.integral_sub (((reg_pick I b j x).int _ _).const_mul _)
      ((reg_weighted I b j x).int _ _), intervalIntegral.integral_const_mul]
    rfl
  linarith only [he, he', h₁, h₂]

variable {I} {μ : Mix (Rule n)} {w : Selector n}

theorem Credits.pick_moment (h : Credits I d w μ) :
    target^2/2 * choiceProb I w j x ^ 2 ≤ μ.avg fun b ↦ weightedPick I b j x := by
  have hx := choiceProb_mem I w j x
  have hz : target * choiceProb I w j x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg target_pos.le hx.1,
      (mul_le_of_le_one_right target_pos.le hx.2).trans (by linarith [target_hi])⟩
  have he := μ.avg_mono fun b ↦ Wait.pick_moment I b j x hz
  rw [avg_sub, μ.avg_mul, μ.avg_const, h.eq] at he
  linarith only [he]

theorem insert_integral (h : F ≤ stock I a univ 1) (hd : 0 ≤ d) (hj : j ∉ U)
    (ht : t ∈ Ico (0 : ℝ) 1) (hr : 0 < r) (hrf : r ≤ F) (hrt : r ≤ 1-t) :
    d*F*(1-r) * weightedPick I b j x - gap I d a U t - charge I d b j x ≤
      ∫ u in (0 : ℝ)..1, insertCost I d a U j x (r*u+(1-r)) := by
  have hc : IntervalIntegrable (fun u ↦ insertCost I d a U j x (r*u+(1-r))) volume 0 1 := by
    have he : IntervalIntegrable (fun u ↦ insertCost I d a U j x (r*u+(1-r))) volume
        ((1-r-(1-r))/r) ((1-(1-r))/r) :=
      (((reg_penalty I d (omitLabel a j) U j x).int (1-r) 1).comp_add_right (1-r)).comp_mul_left
    simpa only [sub_self, zero_div, sub_sub_cancel, div_self hr.ne'] using he
  have hp := (reg_penalty I d b (univ.erase j) j x).int 0 1
  have hw := ((reg_weighted I b j x).int 0 1).const_mul (d*F*(1-r))
  rw [weightedPick, charge, ← intervalIntegral.integral_const_mul]
  have hgap : gap I d a U t = ∫ _ in (0 : ℝ)..1, gap I d a U t := by simp
  conv_lhs => lhs; rhs; rw [hgap]
  rw [← intervalIntegral.integral_sub hw intervalIntegrable_const,
    ← intervalIntegral.integral_sub (hw.sub intervalIntegrable_const) hp]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((hw.sub intervalIntegrable_const).sub hp) hc fun u hu ↦ ?_
  have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have he := insert_bound b j x h hd hj hu'
    (show u ≤ r*u+(1-r) by linarith only [mul_nonneg (sub_nonneg.mpr
      (hrt.trans (sub_le_self 1 ht.1))) (sub_nonneg.mpr hu.2.le)])
    (by linarith only [mul_pos hr (sub_pos.mpr hu.2)])
    (by linarith only [mul_le_mul_of_nonneg_right hrf (sub_nonneg.mpr hu.2.le)])
    ht.1 (by linarith only [hrt, mul_nonneg hr.le hu.1.le])
  linarith only [he]

theorem Credits.insert_type (hc : Credits I d w μ) (h : F ≤ stock I a univ 1)
    (hd : 0 ≤ d) (hj : j ∉ U) (ht : t ∈ Ico (0 : ℝ) 1)
    (hr : 0 < r) (hrf : r ≤ F) (hrt : r ≤ 1-t) :
    r * (d*F*(1-r) * (target^2/2 * choiceProb I w j x ^ 2) -
      gap I d a U t - bill I d μ j x) ≤ ∫ u in 1-r..1, insertCost I d a U j x u := by
  have he := μ.avg_mono fun b ↦ insert_integral b j x h hd hj ht hr hrf hrt
  rw [avg_sub, avg_sub, μ.avg_mul, μ.avg_const, μ.avg_const] at he
  have hp := mul_le_mul_of_nonneg_left (hc.pick_moment j x)
    (mul_nonneg (mul_nonneg hd (hr.le.trans hrf)) (show 0 ≤ 1-r by linarith only [hrt, ht.1]))
  have hi := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (insertCost I d a U j x) r (1-r)
  rw [smul_eq_mul, mul_zero, zero_add, mul_one, add_sub_cancel] at hi
  rw [← hi, bill]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_sub (sub_le_sub hp le_rfl) le_rfl).trans he) hr.le

/-- Averaging over types and comparators gives a premium for every insertion.
The survival floor `F` may be the target rule's actual expiry probability. -/
theorem cross_seed (hc : Credits I d w μ) (h : F ≤ stock I a univ 1)
    (hd : 0 ≤ d) (hj : j ∉ U) (ht : t ∈ Ico (0 : ℝ) 1)
    (hr : 0 < r) (hrf : r ≤ F) (hrt : r ≤ 1-t) :
    d*F*r*(1-r)*target^2*moment I w j/2 - r*rho - (1+r)*gap I d a U t ≤
      premium I d a U j t := by
  have he := (mean_mono (I j) fun x _ ↦ hc.insert_type j x h hd hj ht hr hrf hrt).trans
    (insertion I d a hj ht (by linarith only [hrt]) (by linarith only [hr]))
  rw [Window.mean_mul, Window.mean_sub, Window.mean_sub, mean_const,
    Window.mean_mul, Window.mean_mul] at he
  unfold moment
  linarith only [he, mul_le_mul_of_nonneg_left (hc.cost_label j) hr.le]

end ProphetSeparation.Wait
