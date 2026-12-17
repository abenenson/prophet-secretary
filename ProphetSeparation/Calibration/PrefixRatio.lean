module

public import ProphetSeparation.Calibration.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The prefix test for piecewise fractional ratios

Lower sums accumulate the smaller endpoint value on each interval,
weighted by the increment of the squared coordinate. At a rising
piece the next knot supplies enough credit for the whole piece.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open intervalIntegral

/-- Twice the running weighted integral. -/
def prefixValue (W : ℝ → ℝ) (x : ℝ) := 2 * areaTo (fun z ↦ z * W z) x

variable {W : ℝ → ℝ} {p : ℕ → ℝ} {a b c x : ℝ}

theorem prefix_growth (hw : Continuous W) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : ∀ z ∈ Icc a b, c ≤ W z) :
    prefixValue W a + (b ^ 2 - a ^ 2) * c ≤ prefixValue W b := by
  have ht : Continuous (fun z ↦ z * W z) := continuous_id.mul hw
  have hi : (∫ z in a..b, id z * c) ≤ ∫ z in a..b, z * W z :=
    integral_mono_on hab ((continuous_id.intervalIntegrable _ _).mul_const _)
      (ht.intervalIntegrable _ _) fun z hz ↦ mul_le_mul_of_nonneg_left (hc z hz) (ha.trans hz.1)
  rw [integral_mul_const, ← areaTo_sub continuous_id, areaTo_id, areaTo_id,
    ← areaTo_sub ht] at hi
  unfold prefixValue
  linarith only [hi]

theorem Fractional.average (h : Fractional W a b) (hw : Continuous W) (ha : 0 ≤ a)
    (hab : a < b) (hc : c ≤ prefixValue W a)
    (hl : a ^ 2 * W a ≤ c)
    (hr : b ^ 2 * W b ≤ c + (b ^ 2 - a ^ 2) * min (W a) (W b))
    (hx : x ∈ Icc a b) :
    x ^ 2 * W x ≤ prefixValue W x := by
  rcases le_or_gt (W b) (W a) with hba | hba
  · have hm := h.falling hab hba
    have hu := prefix_growth hw ha hx.1 (c := W x) fun _ hz ↦
      hm ⟨hz.1, hz.2.trans hx.2⟩ hx hz.2
    have he := mul_le_mul_of_nonneg_left
      (hm (left_mem_Icc.mpr hab.le) hx hx.1) (sq_nonneg a)
    linarith only [hl, hc, hu, he]
  · rw [min_eq_left hba.le] at hr
    have hm : ∀ z ∈ Icc a x, W a ≤ W z :=
      fun _ hz ↦ (min_eq_left hba.le).symm.trans_le (h.between ⟨hz.1, hz.2.trans hx.2⟩).1
    have he := mul_le_mul_of_nonneg_left
      ((h.between hx).2.trans_eq (max_eq_right hba.le)) (sq_nonneg x)
    have hd := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (ha.trans hx.1) hx.2 2))
      (sub_nonneg.mpr hba.le)
    linarith only [hr, hc, prefix_growth hw ha hx.1 hm, he, hd]

theorem tariff_of_prefix (hw : Continuous W) (hp : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ W z)
    (hf : ∀ i < 32, Fractional W (tick i) (tick (i+1)))
    (h0 : p 0 = 0) (hstep : ∀ i < 32, p (i+1) = p i +
      (tick (i+1) ^ 2 - tick i ^ 2) * min (W (tick i)) (W (tick (i+1))))
    (ht : ∀ i ≤ 32, tick i ^ 2 * W (tick i) ≤ p i) : Tariff W := by
  have hle (i : ℕ) (hi : i ≤ 32) : p i ≤ prefixValue W (tick i) := by
    induction i with
    | zero => simp [prefixValue, h0, tick, areaTo_zero]
    | succ i ih =>
      rw [hstep i hi]
      exact (add_le_add_left (ih (Nat.le_of_succ_le hi)) _).trans
        (prefix_growth hw (by unfold tick; positivity) (tick_mono (Nat.le_succ i))
          fun _ hz ↦ ((hf i hi).between hz).1)
  refine ⟨hw, hp, ?_⟩
  intro z hz
  have hu : z ∈ Icc (tick 0) (tick 32) := by norm_num [tick]; exact hz
  obtain ⟨i, hi, hx⟩ := grid_case (by decide) hu
  have ha : tick i < tick (i + 1) := by unfold tick; push_cast; linarith
  have hr := ht (i+1) hi
  rw [hstep i hi] at hr
  exact (hf i hi).average hw (by unfold tick; positivity) ha
    (hle i hi.le) (ht i hi.le) hr hx

end ProphetSeparation.Calibration
