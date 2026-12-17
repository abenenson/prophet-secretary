module

public import ProphetSeparation.WindowStrong.Retained
public import ProphetSeparation.Window.Rejection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The starting side of a price crossing

A low initial price would force almost all later rejections to incur
regret, contradicting the exact credits. An affine upper bound in the
comparator's regret covers both the early crossing and the exceptional
large-regret case.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n)


open Date Wait
open Window (opportunity declineDensity decline_total reg_decline decline_le avg_add)

variable {I} {d ε F t : ℝ} {a : Rule n} (b : Rule n) (i : Fin n) (x : ℝ)

theorem declines_le (I : Instance n) : opportunity I b i - select I b i x ≤ 1 := by
  rw [← decline_total]
  simpa using intervalIntegral.integral_mono_on zero_le_one ((reg_decline I b i x).int _ _)
    intervalIntegrable_const (fun _ ht ↦ decline_le I b i x ht)

theorem declines_after (hd : 0 ≤ d) (ht : t ∈ Ico (0:ℝ) 1)
    (hx : live I d b (univ.erase i) t ≤ x - 0.00002) :
    opportunity I b i - select I b i x ≤ t + 50000 * charge I d b i x := by
  let f := declineDensity I b i x
  have hf : Regular f := reg_decline I b i x
  have he : (∫ u in (0:ℝ)..t, f u) ≤ t := by
    simpa using intervalIntegral.integral_mono_on ht.1 (hf.int _ _) intervalIntegrable_const
      (fun _ hu ↦ decline_le I b i x ⟨hu.1, hu.2.trans ht.2.le⟩)
  rw [← decline_total, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.int 0 t) (hf.int _ 1)]
  refine add_le_add he (le_trans ?_ (mul_le_mul_of_nonneg_left
    (charge_lower I d b i x ht.1 ht.2.le le_rfl) (by norm_num)))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo ht.2.le (hf.int _ _)
    (((reg_penalty I d b _ i x).int _ _).const_mul _) fun u hu ↦ ?_
  have hs : u ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans hu.1.le, hu.2⟩
  have hy := (live_anti I d b hd (univ.erase i) ht hs hu.1.le).trans hx
  have hp := mul_le_mul_of_nonneg_left hy (mul_nonneg
    (Window.stock_pos I b (univ.erase i) hs).le (sub_nonneg.mpr (b.bounds i x u).2))
  unfold f declineDensity Window.pick
  linarith only [hp, penalty_pass I d b (univ.erase i) i x hs]

theorem seed_cost (ha : Seed I d a F) : regret I d a ≤ 0.000000000765*F^2 := by
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.pos.le ha.upper 3) (sq_nonneg F)
  norm_num at hp
  linarith only [ha.cost, hp]

theorem startup_gap (ha : Seed I d a F) (h : WaitTight I d ε) (ht : t ∈ Icc (0:ℝ) 1)
    (hl : 0.017 ≤ t) : gap I d a (univ.erase i) t ≤ 0.0000000765 * stock I a (univ.erase i) t := by
  have he := (mul_le_mul_of_nonneg_right (ha.gone_mid i h (by linarith only [hl] : 0.016 ≤ t))
    (gap_nn I d a (univ.erase i) ht)).trans ((gap_one I d a i ht).trans (seed_cost ha))
  have hp : gap I d a (univ.erase i) t ≤ 0.0000000765 * F := by
    apply le_of_mul_le_mul_left _ ha.pos
    linarith only [he, sq_nonneg F]
  exact hp.trans (mul_le_mul_of_nonneg_left (ha.stock_floor _ ht) (by norm_num))

theorem self_drop (ha : Seed I d a F) (h : WaitTight I d ε)
    (ht : t ∈ Ico (0:ℝ) 1) (hl : 0.017 ≤ t) :
    live I d a (univ.erase i) t ≤ live I d a (univ.erase i) 0.017 -
      0.277*F*(t-0.017) + 0.0000000765 := by
  let U := univ.erase i
  have ht' := Set.Ico_subset_Icc_self ht
  have he := posteriorTransport I d a a h.rate (Subset.refl U) (by norm_num : (0:ℝ) ≤ 0.017)
    hl ht.2 (fun j _ ↦ pending_anti I a j ⟨by norm_num, hl.trans_lt ht.2⟩ ht hl)
    (ha.stock_floor U ⟨zero_le_one, le_rfl⟩)
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.drift ha.pos.le)
    (sub_nonneg.mpr hl)
  have hs := mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.277) ha.pos.le) (sub_nonneg.mpr hl))
    (Window.stock_le_one I a U ht.1 ht.2.le)
  apply le_of_mul_le_mul_left _ (Window.stock_pos I a U ht)
  unfold U at *
  linarith only [he, hp, hs, startup_gap i ha h ht' hl]

private theorem cutoff_time {R B : ℝ} (hF : 0.222 < F)
    (hR : 0 ≤ R) (hR' : R ≤ 0.000000000765*F^2) (hB : 0 ≤ B)
    (hb : B ≤ 0.00000036*F^2) :
    ∃ t ∈ Icc (0.017:ℝ) 0.05, 15*Real.sqrt (B+R) + 0.0000200765 ≤ 0.277*F*(t-0.017) ∧
      F^2*t ≤ 0.019*F^2 + 2800000*B := by
  let z := Real.sqrt (B+R)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz' : z^2 = B+R := Real.sq_sqrt (add_nonneg hB hR)
  have hp : 0 < F := by linarith only [hF]
  have hu : z ≤ 0.000602*F := by
    by_contra! hh
    linarith only [hz', hb, hR', sq_nonneg F, pow_lt_pow_left₀ hh
      (by positivity) (by decide : 2 ≠ 0)]
  let t := 0.017 + (15*z + 0.000091*F)/(0.277*F)
  have he : 0.277*F*(t-0.017) = 15*z + 0.000091*F := by
    unfold t
    rw [add_sub_cancel_left, mul_div_cancel₀ _ (by positivity)]
  refine ⟨t, ⟨le_add_of_nonneg_right (by positivity), ?_⟩, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith only [he, hu, hp]
  · change 15*z + _ ≤ _
    linarith only [he, hF]
  linarith only [congrArg (F * ·) he, sq_nonneg (z-0.000032*F), hz', hR', sq_nonneg F, hB]

theorem startup_declines (ha : Seed I d a F) (h : WaitTight I d ε)
    (hx : live I d a (univ.erase i) 0.017 ≤ x) :
    F^2 * (opportunity I b i - select I b i x) ≤
      0.019*F^2 + 2800000*regret I d b + (F^2*50000)*charge I d b i x := by
  by_cases hb : regret I d b ≤ 0.00000036*F^2
  · obtain ⟨t, ht, he, hu⟩ := cutoff_time ha.lower (regret_nn I d a) (seed_cost ha)
      (regret_nn I d b) hb
    have hs : t ∈ Ico (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hy : live I d b (univ.erase i) t ≤ x - 0.00002 := by
      linarith only [he, hx, self_drop i ha h hs ht.1, (abs_le.mp
        (whole_band b a h (univ.erase i) ⟨hs.1, ht.2⟩)).2]
    linarith only [hu, mul_le_mul_of_nonneg_left (declines_after b i x h.rate hs hy) (sq_nonneg F)]
  have hn := mul_nonneg (sq_nonneg F) (charge_nn I d b i x)
  linarith only [hb, hn, sq_nonneg F, mul_le_mul_of_nonneg_left (declines_le b i x I) (sq_nonneg F)]

theorem startup {w : Selector n} {μ : Mix (Rule n)} (ha : Seed I d a F)
    (h : WaitTight I d ε) (hc : Credits I d w μ) (hw : choiceProb I w i x ≤ 0.97)
    (hb : bill I d μ i x < 0.00000001) : x < live I d a (univ.erase i) 0.017 := by
  by_contra! hx
  have he := μ.avg_mono fun b ↦ startup_declines b i x ha h hx
  rw [μ.avg_mul, avg_add, avg_add, μ.avg_const, μ.avg_mul, μ.avg_mul] at he
  have hu := hc.cost
  unfold rho at hu
  have hl : 0.021 ≤ target*(1-choiceProb I w i x) := by
    linarith only [mul_le_mul target_lo.le (show (0.03:ℝ) ≤ 1-choiceProb I w i x by linarith)
      (by norm_num) target_pos.le]
  have hh := mul_le_mul_of_nonneg_left (hl.trans (hc.rejection i x)) (sq_nonneg F)
  unfold bill at hb
  linarith only [he, hu, hh, pow_le_pow_left₀ (by norm_num) ha.lower.le 2,
    mul_le_mul_of_nonneg_left hb.le (sq_nonneg F)]

end ProphetSeparation.WindowStrong
