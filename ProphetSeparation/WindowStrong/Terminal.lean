module

public import ProphetSeparation.WindowStrong.Startup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A terminal margin with the distinguished label absent

At the terminal date enough of the mixture's acceptance credit has
already been spent that a high absent price would violate the type's
loss budget. We keep the absent margin weighted by survival.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n)


open Date Wait
open Window (pick pick_mem reg_pick)

variable {I} {d ε F t s : ℝ} {a : Rule n} (b : Rule n)
  (i j : Fin n) (x : ℝ) {w : Selector n} {μ : Mix (Rule n)}

/-- Terminal date for a type with winning probability `W`. -/
def terminalDate (F W : ℝ) := 1-0.6*F*W

/-- Acceptance mass spent through the given time, conditional on the type. -/
def spent (I : Instance n) (b : Rule n) (i : Fin n) (x s : ℝ) :=
  ∫ u in (0:ℝ)..s, pick I b i x u

variable {i j} {U : Finset (Fin n)}

theorem omitted_gap (ha : Seed I d a F) (hne : j ≠ i) (ht : t ∈ Icc (0:ℝ) 1)
    {p c : ℝ} (hp : 0 < p) (hi : p*F ≤ gone I a i t) (hj : p*F ≤ gone I a j t)
    (hc : 0.00000000612*0.5 ≤ p*p*c) :
    gap I d a ((univ.erase i).erase j) t ≤ c*F^2 := by
  have hf := ha.pos
  have h1 := mul_le_mul hi hj (mul_nonneg hp.le hf.le) (gone_mem I a i ht.1).1
  have he := (mul_le_mul_of_nonneg_right h1 (gap_nn I d a ((univ.erase i).erase j) ht)).trans
    ((gap_two I d a i hne ht).trans ha.cost)
  apply le_of_mul_le_mul_left _ (show 0 < p*F*(p*F) by positivity)
  refine he.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hf.le 4),
    mul_le_mul_of_nonneg_right ha.upper (pow_nonneg hf.le 4)]

theorem late_gap (ha : Seed I d a F) (hne : j ≠ i)
    (ht : t ∈ Icc (0:ℝ) 1) (hl : 1-t ≤ 0.6*F) :
    gap I d a ((univ.erase i).erase j) t ≤ 0.0000000192*F^2 := by
  exact omitted_gap ha hne ht (p := 0.4) (by norm_num)
    (by linarith only [hl, ha.gone_floor i ht]) (by linarith only [hl, ha.gone_floor j ht])
    (by norm_num)

variable (i)

theorem spent_lower (hc : Credits I d w μ) (hs : s ∈ Icc (0:ℝ) 1) :
    target*choiceProb I w i x - (1-s) ≤ μ.avg (fun b ↦ spent I b i x s) := by
  rw [← hc.eq, ← μ.avg_const (1-s), ← Window.avg_sub]
  refine μ.avg_mono fun c ↦ ?_
  have hf := reg_pick I c i x
  have he : (∫ u in s..1, pick I c i x u) ≤ 1-s := by
    simpa using intervalIntegral.integral_mono_on hs.2 (hf.int _ _) intervalIntegrable_const
      (fun u hu ↦ (pick_mem I c i x ⟨hs.1.trans hu.1, hu.2⟩).2)
  change (∫ u in (0:ℝ)..1, pick I c i x u) - _ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.int 0 s) (hf.int _ 1), spent]
  linarith only [he]

theorem spend_compare (ha : Seed I d a F) (hd : 0 ≤ d) (hu : U ⊆ univ.erase i)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) (hc : 1-t ≤ F*(1-s)) :
    (d*F*(t-s) - gap I d a U t - stock I a U t*(x-live I d a U t)) *
      spent I b i x s ≤ charge I d b i x := by
  refine le_trans ?_ (charge_lower I d b i x le_rfl hs (hst.trans ht.le))
  rw [spent, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hs (((reg_pick I b i x).int _ _).const_mul _)
    ((reg_penalty I d b _ i x).int _ _) fun u hv ↦ ?_
  have hs' : u ∈ Ico (0:ℝ) 1 := ⟨hv.1, hv.2.trans_lt (hst.trans_lt ht)⟩
  rw [mul_comm]
  refine le_trans ?_ (pick_compare b i x ha.expiry hd hu hs' (hv.2.trans hst) ht
    (hc.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hv.2 _) ha.pos.le)))
  exact mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hv.2 _) (mul_nonneg hd ha.pos.le)) le_rfl) le_rfl)
    (pick_mem I b i x (Set.Ico_subset_Icc_self hs')).1

variable {W : ℝ}

theorem terminal_mem (ha : Seed I d a F) (hw : 0 < W) (hu : W ≤ 1) :
    terminalDate F W ∈ Ico (0.017:ℝ) 1 := by
  have hf := ha.pos
  unfold terminalDate
  exact ⟨by linarith only [mul_le_mul ha.upper hu hw.le (by norm_num)],
    sub_lt_self _ (by positivity)⟩

private theorem terminal_slack (ha : Seed I d a F) (h : WaitTight I d ε)
    (hw : 0.003 ≤ W) :
    0.017*W + 0.06*F*W + 0.0000000192*F^2 ≤ d*F*(terminalDate F W-(1-0.64*W)) := by
  have hn : 0 ≤ W := by linarith only [hw]
  have hf := ha.pos
  have he : 0.017 + 0.0600032*F ≤ 0.277*F*(0.64-0.6*F) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha.lower.le) (sub_nonneg.mpr ha.upper),
      ha.upper, ha.lower]
  have hl : 0 ≤ terminalDate F W - (1-0.64*W) := by
    unfold terminalDate
    linarith only [hn, mul_le_mul_of_nonneg_right ha.upper hn]
  have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.drift hf.le) hl
  unfold terminalDate at hz ⊢
  linarith only [hz, mul_le_mul_of_nonneg_right he hn, mul_le_mul_of_nonneg_right ha.upper hf.le,
    mul_le_mul_of_nonneg_left hw hf.le]

theorem terminal (ha : Seed I d a F) (h : WaitTight I d ε) (hc : Credits I d w μ)
    (hne : j ≠ i) (hw : 0.003 ≤ choiceProb I w i x) (hb : bill I d μ i x < 0.00000001) :
    let W := choiceProb I w i x
    let T := terminalDate F W
    let O := (univ.erase i).erase j
    0.06*F*W ≤ stock I a O T * (x-live I d a O T) := by
  intro W T O
  by_contra! hx
  let u := 1-0.64*W
  have hf := ha.pos
  have hl : 0 < W := lt_of_lt_of_le (by norm_num) hw
  have hu : W ≤ 1 := (choiceProb_mem I w i x).2
  have hs : u ∈ Icc (0:ℝ) 1 := by unfold u; constructor <;> linarith only [hl, hu]
  have ht : T ∈ Icc (0:ℝ) 1 := ⟨le_trans (by norm_num) (terminal_mem ha hl hu).1,
    (terminal_mem ha hl hu).2.le⟩
  have hst : u ≤ T := by
    unfold T terminalDate u
    linarith only [hl, mul_le_mul_of_nonneg_right ha.upper hl.le]
  have hpt : 1-T ≤ F*(1-u) := by
    unfold T terminalDate u
    linarith only [mul_pos hf hl]
  have hg := late_gap ha hne ht (by
    unfold T terminalDate
    linarith only [mul_le_mul_of_nonneg_left hu hf.le])
  have he := μ.avg_mono fun b ↦ spend_compare b i x ha h.rate
    (erase_subset j (univ.erase i)) hs.1 hst (terminal_mem ha hl hu).2 hpt
  rw [μ.avg_mul] at he
  have hp : 0.073*W ≤ μ.avg (fun b ↦ spent I b i x u) := by
    refine le_trans ?_ (spent_lower i x hc hs)
    change _ ≤ target*W - (1-u)
    unfold u
    linarith only [mul_le_mul_of_nonneg_right target_lo.le hl.le]
  have hm : 0.017*W ≤ d*F*(T-u) - gap I d a O T - stock I a O T * (x-live I d a O T) := by
    have hs' := terminal_slack ha h hw
    change 0.017*W + 0.06*F*W + 0.0000000192*F^2 ≤ d*F*(T-u) at hs'
    change gap I d a O T ≤ _ at hg
    linarith only [hg, hs', hx]
  have hq := (mul_le_mul hm hp (by positivity) (le_trans (by positivity) hm)).trans he
  have hk : 0.00000001 ≤ 0.017*W*(0.073*W) := by
    have hz : 0.003 ≤ W := hw
    linarith only [pow_le_pow_left₀ (by norm_num) hz 2]
  exact hb.not_ge (hk.trans hq)

end ProphetSeparation.WindowStrong
