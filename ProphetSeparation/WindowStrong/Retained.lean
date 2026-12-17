module

public import ProphetSeparation.WindowStrong.Protect
public import ProphetSeparation.Waiting.Gone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Retained mass and second moment

Pick a label with substantial second moment and few high-score rivals.
Discard types whose mixture-averaged charge is too large. The remaining
winner mass compensates for the square of the selected moment.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n)


open Date Wait
open Window (Ranked amount mean_mul mean_add)

variable (w : Selector n) (j : Fin n)

/-- The moment and the winner mass estimates used in the crossing argument. -/
structure Core (m : ℝ) : Prop where
  lo : 0.029 ≤ m
  hi : m ≤ 0.8
  second : m ≤ moment I w j
  share : m < 0.8 → ((I j).mean (choiceProb I w j))^2 ≤ m
  high : rivals I w j ≤ 0.06

/-- Lower cutoff for retained scores. -/
def cutoff (m : ℝ) : ℝ := if m ≤ 0.08 then 0.015 else 0.003

/-- Coefficient of the typewise charge after multiplying by twice the cap. -/
def coeff (m : ℝ) : ℝ := if m ≤ 0.08 then 0.000015 else 0.0000035

/-- Indicator that a type survives both the score and loss cutoffs. -/
def kept (d : ℝ) (μ : Mix (Rule n)) (m : ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  if bill I d μ i x < 0.00000001 then middle I w (cutoff m) i x else 0

variable {I w j} {m d ε : ℝ} {μ : Mix (Rule n)}

theorem cutoff_bounds (m : ℝ) : 0.003 ≤ cutoff m ∧ cutoff m ≤ 0.015 := by
  unfold cutoff
  split <;> constructor <;> norm_num

theorem coeff_bounds (m : ℝ) : 0 < coeff m ∧ coeff m ≤ 0.000015 := by
  unfold coeff
  split <;> constructor <;> norm_num

theorem core_exists (hn : 0 < n) (h : WaitTight I d ε) (hw : Ranked w) :
    ∃ j m, Core I w j m := by
  suffices ∃ j, 0.029 ≤ moment I w j ∧ rivals I w j ≤ 0.06 by
    obtain ⟨i, hi, hr⟩ := this
    refine ⟨i, min (moment I w i) 0.8, le_min hi (by norm_num), min_le_right _ _,
      min_le_left _ _, ?_, hr⟩
    intro he
    rw [min_eq_left (show moment I w i < 0.8 by simpa using he).le]
    exact moment_lower I w i
  obtain ⟨i, hi⟩ := heavy_share hw h
  rcases le_or_gt (rivals I w i) 0.06 with hr | hr
  · refine ⟨i, ?_, hr⟩
    linarith only [moment_lower I w i, pow_le_pow_left₀ (by norm_num) hi.le 2]
  obtain ⟨j, hj⟩ := high_tail (I := I) hw hn
  let f := fun i ↦ (I i).mean (fun v ↦ choiceProb I w i v * high I w i v)
  have hf (i) : 0 ≤ f i := mean_nn (I i) fun v _ ↦
    mul_nonneg (choiceProb_mem I w i v).1 (high_mem i v).1
  have hsum (k) : ∑ i, f i = f k + rivals I w k := (add_sum_erase _ f (mem_univ k)).symm
  have hl : 0.03 ≤ f j := by linarith only [hsum i, hsum j, hr, hj, hf i]
  refine ⟨j, le_trans (b := 0.97*f j) (by linarith only [hl]) ?_, by linarith only [hj]⟩
  unfold f
  rw [← mean_mul]
  refine mean_mono (I j) fun v _ ↦ ?_
  have hp := (choiceProb_mem I w j v).1
  unfold high
  split
  · rename_i hx
    linarith only [mul_le_mul_of_nonneg_right hx.le hp]
  simpa using sq_nonneg (choiceProb I w j v)

theorem retained_cost (hc : Credits I d w μ) (j : Fin n) (m : ℝ) :
    off I w j (middle I w (cutoff m)) - 0.00101 ≤ off I w j (kept I w d μ m) := by
  have he : off I w j (middle I w (cutoff m)) ≤ off I w j (kept I w d μ m) +
      100000000 * ∑ i ∈ univ.erase j, (I i).mean (bill I d μ i) := by
    unfold off
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← mean_mul, ← mean_add]
    refine mean_mono (I i) fun x _ ↦ ?_
    have hb := bill_nn I d μ i x
    have hx := choiceProb_mem I w i x
    simp only [kept]
    split
    · linarith only [hb]
    rename_i h
    unfold middle
    split <;> linarith only [h, hx.2]
  have hh := hc.cost_all
  rw [amount, ← add_sum_erase _ _ (mem_univ j)] at hh
  have hn : 0 ≤ (I j).mean (bill I d μ j) := mean_nn _ fun x _ ↦ bill_nn I d μ j x
  unfold rho at hh
  linarith only [he, hh, hn]

theorem Core.mass_bound (c : Core I w j m) (hw : Ranked w) (hc : Credits I d w μ)
    (hm : m < 0.8) {p : ℝ} (hp : 0 ≤ p) (hu : m ≤ p^2) :
    1-p-0.06-cutoff m-0.00101 ≤ off I w j (kept I w d μ m) := by
  have hle : (I j).mean (choiceProb I w j) ≤ p := by
    by_contra! hh
    exact (pow_lt_pow_left₀ hh hp (by decide : 2 ≠ 0)).not_ge ((c.share hm).trans hu)
  have h0 : 0 ≤ cutoff m := le_trans (by norm_num) (cutoff_bounds m).1
  linarith only [moderate_lower (I := I) j hw h0, retained_cost hc j m, hle, c.high]

theorem Core.small (c : Core I w j m) (hw : Ranked w) (hc : Credits I d w μ)
    (hm : m ≤ 0.08) : 0.000608 ≤ m^2 * off I w j (kept I w d μ m) := by
  have hl : m < 0.8 := by linarith
  have he : cutoff m = 0.015 := ite_eq_left hm
  rcases le_total m 0.04 with hh | hh
  · have hb := c.mass_bound hw hc hl (p := 0.2) (by norm_num) (by linarith only [hh])
    rw [he] at hb
    exact le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) c.lo 2)
      hb (by norm_num) (sq_nonneg _))
  have hb := c.mass_bound hw hc hl (p := 0.283) (by norm_num) (by linarith only [hm])
  rw [he] at hb
  exact le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) hh 2)
    hb (by norm_num) (sq_nonneg _))

theorem Core.large (c : Core I w j m) (hw : Ranked w) (hc : Credits I d w μ)
    (ht : WaitTight I d ε) (hm : 0.08 < m) :
    0.00255 ≤ m^2 * off I w j (kept I w d μ m) := by
  have he : cutoff m = 0.003 := ite_eq_right (not_le.mpr hm)
  rcases c.hi.eq_or_lt with hx | hl
  · have hb := retained_cost hc j m
    rw [he] at hb
    rw [hx] at hb ⊢
    linarith only [hb, moderate_rivals j ht hw c.high]
  rcases le_total m 0.25 with hh | hh
  · have hb := c.mass_bound hw hc hl (p := 0.5) (by norm_num) (by linarith only [hh])
    rw [he] at hb
    exact le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) hm.le 2)
      hb (by norm_num) (sq_nonneg _))
  have hb := c.mass_bound hw hc hl (p := 0.895) (by norm_num) (by linarith only [hl])
  rw [he] at hb
  exact le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) hh 2)
    hb (by norm_num) (sq_nonneg _))

/-- Enough retained mass to exceed the entire seed budget at the claimed
per-winner charge. -/
theorem Core.cover (c : Core I w j m) (hw : Ranked w) (hc : Credits I d w μ)
    (ht : WaitTight I d ε) :
    1.446*0.00000000612 < coeff m * m^2 * off I w j (kept I w d μ m) := by
  rw [mul_assoc, coeff]
  split
  · rename_i hm
    linarith only [c.small hw hc hm]
  rename_i hm
  linarith only [c.large hw hc ht (not_le.mp hm)]

end ProphetSeparation.WindowStrong
