module

public import ProphetSeparation.Waiting.Common
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Whole-band area estimate

A price curve with minimum downward slope has a clamped crossing with
any fixed offer. A tent centered there controls the mass of disagreement
that can be hidden in a narrow band.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset


open MeasureTheory
open Set (Icc Ico Ioo)

/-- Tent of half-width `a` centered at `z`. -/
def tent (z a u : ℝ) := max (a-|u-z|) 0

variable {a z t : ℝ}

theorem tent_area (z : ℝ) (ha : 0 ≤ a) :
    (∫ u in z-a..z+a, tent z a u) = a^2 := by
  have hc : Continuous (tent z a) := by unfold tent; fun_prop
  have hl : (∫ u in z-a..z, tent z a u) = ∫ u in z-a..z, u - (z-a) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (sub_le_self _ ha) fun u hu ↦ ?_
    rw [tent, abs_of_nonpos (sub_nonpos.mpr hu.2.le), max_eq_left (by linarith [hu.1])]
    ring
  have hr : (∫ u in z..z+a, tent z a u) = ∫ u in z..z+a, (z+a) - u := by
    refine intervalIntegral.integral_congr_Ioo_of_le (le_add_of_nonneg_right ha) fun u hu ↦ ?_
    rw [tent, abs_of_nonneg (sub_nonneg.mpr hu.1.le), max_eq_left (by linarith [hu.2])]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (z-a) z)
    (hc.intervalIntegrable _ (z+a)), hl, hr,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    integral_id, integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]
  ring

theorem tent_bound (ha : 0 ≤ a) (hz : z ∈ Icc (0:ℝ) t) :
    (∫ u in (0:ℝ)..t, tent z a u) ≤ a^2 := by
  have hc : Continuous (tent z a) := by unfold tent; fun_prop
  refine le_trans (intervalIntegral.integral_mono_interval (neg_nonpos.mpr ha) (hz.1.trans hz.2)
    (le_add_of_nonneg_right ha) (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    (hc.intervalIntegrable _ _)) ?_
  have hl : (∫ u in -a..z-a, tent z a u) = 0 := by
    have he : (∫ u in -a..z-a, tent z a u) = ∫ _ in -a..z-a, (0:ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [hz.1]) fun u hu ↦ ?_
      exact max_eq_right (by linarith [hu.2, neg_le_abs (u-z)])
    simp [he]
  have hr : (∫ u in z+a..t+a, tent z a u) = 0 := by
    have he : (∫ u in z+a..t+a, tent z a u) = ∫ _ in z+a..t+a, (0:ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [hz.2]) fun u hu ↦ ?_
      exact max_eq_right (by linarith [hu.1, le_abs_self (u-z)])
    simp [he]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-a) (z-a))
    (hc.intervalIntegrable _ (t+a)), hl, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (z-a) (z+a))
    (hc.intervalIntegrable _ (t+a)), hr, add_zero, tent_area z ha]

theorem clamped {f : ℝ → ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t))
    (hs : ∀ u ∈ Icc (0:ℝ) t, ∀ v ∈ Icc (0:ℝ) t, u ≤ v → f v + 0.022*(v-u) ≤ f u) (x : ℝ) :
    ∃ z ∈ Icc (0:ℝ) t, ∀ u ∈ Icc (0:ℝ) t, 0.022*|u-z| ≤ |f u - x| := by
  by_cases h : f 0 ≤ x
  · refine ⟨0, ⟨le_rfl, ht⟩, fun u hu ↦ ?_⟩
    rw [sub_zero, abs_of_nonneg hu.1]
    linarith only [hs 0 ⟨le_rfl, ht⟩ u hu hu.1, h, neg_le_abs (f u-x)]
  by_cases h' : x ≤ f t
  · refine ⟨t, ⟨ht, le_rfl⟩, fun u hu ↦ ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
    linarith only [hs u hu t ⟨ht, le_rfl⟩ hu.2, h', le_abs_self (f u-x)]
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' ht hf
    (show x ∈ Set.Icc (f t) (f 0) from ⟨(not_le.mp h').le, (not_le.mp h).le⟩)
  refine ⟨z, hz, fun u hu ↦ ?_⟩
  rcases le_total u z with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith only [hs u hu z hz hle, he, le_abs_self (f u-x)]
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith only [hs z hz u hu hle, he, neg_le_abs (f u-x)]

/-- A density bounded by one cannot concentrate too much mass near a crossing. -/
theorem band {f g : ℝ → ℝ} (ht : 0 ≤ t) (hz : z ∈ Icc (0:ℝ) t)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t)
    (hu : ∀ u ∈ Icc (0:ℝ) t, |f u| ≤ 1)
    (he : ∀ u ∈ Icc (0:ℝ) t, 0.47 * (|f u| * (0.022*|u-z|)) ≤ g u) :
    0.47 * 0.022 / 4 * (∫ u in (0:ℝ)..t, f u)^2 ≤ ∫ u in (0:ℝ)..t, g u := by
  let q := ∫ u in (0:ℝ)..t, |f u|
  have hq : |∫ u in (0:ℝ)..t, f u| ≤ q :=
    intervalIntegral.abs_integral_le_integral_abs ht
  have ha : 0 ≤ q/2 := div_nonneg ((abs_nonneg _).trans hq) (by norm_num)
  let a := q/2
  have hc : Continuous (tent z a) := by unfold tent; fun_prop
  have hm := intervalIntegral.integral_mono_on ht
    (((hf.abs.const_mul a).sub (hc.intervalIntegrable _ _)).const_mul (0.47*0.022)) hg
    (fun u h ↦ show 0.47 * 0.022 * (a*|f u| - tent z a u) ≤ g u from by
      have hl : (a-|u-z|)*|f u| ≤ tent z a u :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans
          (mul_le_of_le_one_right (le_max_right _ _) (hu u h))
      linarith only [hl, he u h])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hf.abs.const_mul a)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hm
  have hs := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs] at hs
  have ht' := tent_bound ha hz
  unfold a at hm
  unfold q at hs ht'
  linarith only [hm, hs, ht']

open Date

variable {n : ℕ} {I : Instance n} {d ε : ℝ} (a b : Rule n) (i : Fin n) (x : ℝ)

theorem WaitTight.band_charge (h : WaitTight I d ε)
    (hr : regret I d a + regret I d b ≤ 0.00001) (ht : t ∈ Icc (0:ℝ) 0.05) :
    0.47 * 0.022 / 4 * ((∫ u in (0:ℝ)..t, a.accept i x u) -
      ∫ u in (0:ℝ)..t, b.accept i x u)^2 ≤ charge I d a i x + charge I d b i x := by
  let U := univ.erase i
  let c := common a b
  have ht' : t ≤ 1 := by linarith [ht.2]
  have hf := (live_cont I d c U).mono (show Set.Icc (0:ℝ) t ⊆ Set.Ico 0 1 from
    fun _ hu ↦ ⟨hu.1, by linarith [hu.2, ht.2]⟩)
  obtain ⟨z, hz, he⟩ := clamped ht.1 hf (fun u hu v hv huv ↦
    h.early_live U c hu.1 huv (by linarith [hv.2, ht.2])) x
  have ha := (reg_penalty I d a U i x).int 0 t
  have hb := (reg_penalty I d b U i x).int 0 t
  refine le_trans ?_ (add_le_add (charge_lower I d a i x le_rfl ht.1 ht')
    (charge_lower I d b i x le_rfl ht.1 ht'))
  rw [← intervalIntegral.integral_add ha hb,
    ← intervalIntegral.integral_sub ((a.reg i x).int _ _) ((b.reg i x).int _ _)]
  refine band ht.1 hz (((a.reg i x).int _ _).sub ((b.reg i x).int _ _)) (ha.add hb) ?_ ?_
  · intro u _
    exact abs_le.mpr ⟨by linarith [(a.bounds i x u).1, (b.bounds i x u).2],
      by linarith [(a.bounds i x u).2, (b.bounds i x u).1]⟩
  intro u hu
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he u hu)
    (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 0.47)).trans
    (h.disagreement a b U i x hr ⟨hu.1, hu.2.trans ht.2⟩)

theorem mean_square (L : Law) (f : ℝ → ℝ) : (L.mean f)^2 ≤ L.mean (fun x ↦ f x ^ 2) := by
  have he := mean_mono L (f := fun x ↦ 2*L.mean f*f x - (L.mean f)^2)
    (g := fun x ↦ f x ^ 2) fun x _ ↦ by linarith only [sq_nonneg (L.mean f - f x)]
  rw [Window.mean_sub, Window.mean_mul, mean_const] at he
  linarith only [he]

theorem WaitTight.survival_square (h : WaitTight I d ε) (ht : t ∈ Icc (0:ℝ) 0.05) :
    0.47 * 0.022 / 4 * (survive I a i t - survive I b i t)^2 ≤
      regret I d a + regret I d b := by
  by_cases hr : regret I d a + regret I d b ≤ 0.00001
  · have he := mean_mono (I i) fun v _ ↦ h.band_charge a b i v hr ht
    rw [Window.mean_mul, Window.mean_add] at he
    have hs := mean_square (I i) (fun x ↦ (∫ u in (0:ℝ)..t, a.accept i x u) -
      ∫ u in (0:ℝ)..t, b.accept i x u)
    rw [Window.mean_sub] at hs
    unfold survive
    linarith only [hs, he, label_charge I d a i, label_charge I d b i]
  have ha := survive_mem I a i ht.1
  have hb := survive_mem I b i ht.1
  have he : |survive I a i t - survive I b i t| ≤ 0.05 :=
    abs_le.mpr ⟨by linarith [ha.1, hb.2, ht.2], by linarith [ha.2, hb.1, ht.2]⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  linarith only [hr, hs]

theorem WaitTight.pending_stability (h : WaitTight I d ε) (ht : t ∈ Icc (0:ℝ) 0.05) :
    (1-20.74*Real.sqrt (regret I d a + regret I d b))*pending I a i t ≤ pending I b i t := by
  have he := h.survival_square a b i ht
  let q := Real.sqrt (regret I d a + regret I d b)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq' : q^2 = regret I d a + regret I d b :=
    Real.sq_sqrt (add_nonneg (regret_nn I d a) (regret_nn I d b))
  have hx : survive I b i t - survive I a i t ≤ 19.7*q := by
    by_contra! hh
    have hp := pow_lt_pow_left₀ hh (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow, hq', ← neg_sub (survive I a i t), neg_sq] at hp
    norm_num at hp he
    linarith only [he, hp, regret_nn I d a, regret_nn I d b]
  have hl : 0.95 ≤ survive I b i t := by linarith [(survive_mem I b i ht.1).1, ht.2]
  have hm : (1-20.74*q)*survive I b i t ≤ survive I a i t := by
    linarith only [hx, hq, mul_le_mul_of_nonneg_left hl hq]
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  rw [pending, pending, ← mul_div_assoc, div_le_div_iff₀ (survive_pos I a i ht')
    (survive_pos I b i ht'), mul_right_comm, mul_comm (1-t)]
  exact mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr ht'.2.le)

theorem live_nn (hd : 0 ≤ d) (U : Finset (Fin n)) (ht : t ∈ Ico (0:ℝ) 1) :
    0 ≤ live I d a U t := by
  refine div_nonneg (Window.total_nn I a U _ (Set.Ico_subset_Icc_self ht) fun S _ ↦ ?_)
    (Window.stock_pos I a U ht).le
  exact add_nonneg (net_nn I d S _) (mul_nonneg hd (sub_nonneg.mpr ht.2.le))

/-- Stability throughout the early interval, uniformly in the set of labels. -/
theorem WaitTight.stability (h : WaitTight I d ε) (U : Finset (Fin n))
    (ht : t ∈ Icc (0:ℝ) 0.05) :
    live I d a U t ≤ live I d b U t + 15*Real.sqrt (regret I d a + regret I d b) := by
  let z := Real.sqrt (regret I d a + regret I d b)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have he : (1-20.74*z) * live I d a U t ≤ live I d b U t := by
    rcases le_or_gt (1-20.74*z) 0 with hp | hp
    · exact (mul_nonpos_of_nonpos_of_nonneg hp (live_nn a h.rate U ht')).trans
        (live_nn b h.rate U ht')
    have hl : 1-20.74*z ≤ 1 := by linarith
    simpa only [price_empty] using price_ratio I d a b h.rate
      (disjoint_empty_right (s := U)) ht' ht' le_rfl hp hl
      (mul_le_of_le_one_left (sub_nonneg.mpr ht'.2.le) hl)
      (fun j _ ↦ h.pending_stability a b j ht)
  change _ ≤ _ + 15*z
  linarith only [he, hz, mul_le_mul_of_nonneg_left (h.live_le a U ht') hz]

/-- Under `WaitTight`, at any date in the first five percent of the horizon,
the prices induced by two arbitrary rules differ by at most fifteen times the
square root of their combined regret. This holds for every subset of labels. -/
theorem whole_band (h : WaitTight I d ε) (U : Finset (Fin n))
    (ht : t ∈ Icc (0:ℝ) 0.05) :
    |live I d a U t - live I d b U t| ≤ 15*Real.sqrt (regret I d a + regret I d b) := by
  have hb := h.stability b a U ht
  rw [add_comm (regret I d b)] at hb
  exact abs_le.mpr ⟨by linarith only [hb], by linarith only [h.stability a b U ht]⟩

end ProphetSeparation.Wait
