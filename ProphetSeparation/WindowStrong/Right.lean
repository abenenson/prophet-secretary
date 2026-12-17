module

public import ProphetSeparation.WindowStrong.Left
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The right interval near expiry

The interval is short enough to preserve at least 96 percent of the
initial pending duration. This gives a triangular lower bound with
the same coefficient for a root and for the terminal fallback.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong.Offer

open Finset

open Date Wait
open Set (Icc Ico Ioo)

variable {n : ℕ} {p : Offer n} {z t : ℝ}

variable (p)

/-- Right endpoint of the integration interval. -/
def right (z : ℝ) := z + (1-z)*p.rate z/0.723

variable {p}

theorem rate_mem (p : Offer n) (z : ℝ) : 0 < p.rate z ∧ p.rate z ≤ 0.0236 := by
  have h1 : 0 < p.rightFactor z ∧ p.rightFactor z ≤ 0.059 := by
    unfold rightFactor
    split <;> constructor <;> norm_num
  have hf := p.seed.pos
  have hm := p.mass_pos
  unfold rate
  exact ⟨mul_pos (mul_pos h1.1 hf) hm, le_trans
    (mul_le_mul (mul_le_mul h1.2 p.seed.upper hf.le (by norm_num))
      p.core.hi hm.le (by norm_num)) (by norm_num)⟩

theorem Crossing.right_le (hz : p.Crossing z) : z ≤ p.right z :=
  le_add_of_nonneg_right (div_nonneg
    (mul_pos (sub_pos.mpr hz.mem.2) (p.rate_mem z).1).le (by norm_num))

theorem Crossing.remaining (hz : p.Crossing z) (ht : t ≤ p.right z) :
    0.96*(1-z) ≤ 1-t := by
  unfold right at ht
  norm_num at ht
  linarith only [ht, hz.mem.2, mul_le_mul_of_nonneg_left (p.rate_mem z).2
    (sub_nonneg.mpr hz.mem.2.le)]

theorem Crossing.right_lt (hz : p.Crossing z) : p.right z < 1 := by
  linarith only [hz.remaining (le_refl (p.right z)), hz.mem.2]

theorem Crossing.stock_ratio (hz : p.Crossing z) (ht : t ∈ Ico (0:ℝ) 1) :
    p.F*p.Z z ≤ p.Z t :=
  (mul_le_of_le_one_right p.seed.pos.le (p.stock_le hz.mem)).trans (p.stock_ge ht)

theorem Crossing.right_absent (hz : p.Crossing z) (hl : 1-z ≤ 0.6*p.F)
    (ht : t ∈ Ico (0:ℝ) 1) (hzt : z ≤ t) :
    p.F*((1-z)*p.rate z) ≤ p.rejected t := by
  have hf := p.seed.pos
  have hp := mul_pos (sub_pos.mpr hz.mem.2) (p.rate_mem z).1
  have he := hz.short_margin hl
  have hx : 0 < p.absent z := pos_of_mul_pos_right (hp.trans_le he) (p.gone_nn hz.mem.1)
  have hn : 0 < p.x-p.B z := pos_of_mul_pos_right hx (p.stock_nn hz.mem).le
  refine le_trans (mul_le_mul_of_nonneg_left he hf.le) ?_
  rw [rejected, rejected, mul_left_comm p.F]
  refine mul_le_mul (p.gone_mono hzt) ?_ (mul_pos hf hx).le (p.gone_nn ht.1)
  rw [absent, absent, ← mul_assoc]
  exact mul_le_mul (hz.stock_ratio ht) (sub_le_sub le_rfl (p.B_anti hz.mem ht hzt))
    hn.le (p.stock_nn ht).le

theorem Crossing.right_present (hz : p.Crossing z) (hl : 1-z ≤ 0.6*p.F)
    (ht : t ∈ Ico (0:ℝ) 1) (hzt : z ≤ t) (hu : t ≤ p.right z) :
    0.96*p.F*((1-z)*p.rate z - 0.723*(t-z)) ≤ p.present t := by
  have hp := sub_pos.mpr hz.mem.2
  have he := (hz.short_margin hl).trans hz.pending
  have hx := p.P_drop hz.mem.1 ht.2 hzt
  have hv := mul_le_of_le_one_right (mul_nonneg hp.le
    (sub_nonneg.mpr (p.P_anti hz.mem ht hzt))) (p.stock_le hz.mem)
  have hy : (1-z)*p.rate z - 0.723*(t-z) ≤ (1-z)*p.Z z*(p.P t-p.x) := by
    unfold present at he
    linarith only [he, hx, hv]
  have hn : 0 ≤ (1-z)*p.rate z - 0.723*(t-z) := by
    unfold right at hu
    norm_num at hu
    linarith only [hu]
  have hh := nonneg_of_mul_nonneg_right (hn.trans hy) (mul_pos hp (p.stock_nn hz.mem))
  have hb := mul_le_mul (hz.remaining hu) (hz.stock_ratio ht)
    (mul_pos p.seed.pos (p.stock_nn hz.mem)).le (sub_nonneg.mpr ht.2.le)
  unfold present
  linarith only [mul_le_mul_of_nonneg_left hy
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.96) p.seed.pos.le), mul_le_mul_of_nonneg_right hb hh]

theorem Crossing.right_area (hz : p.Crossing z) (hl : 1-z ≤ 0.6*p.F) :
    0.96*p.F*((1-z)*p.rate z)^2 ≤ 1.446*p.fee := by
  have he : 0.723*(p.right z-z) = (1-z)*p.rate z := by unfold right; ring
  rw [← he, ← mul_one (1.446:ℝ)]
  refine p.triangle false hz.mem.1 hz.right_le hz.right_lt.le zero_lt_one fun t ht ↦ ?_
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨hz.mem.1.trans ht.1.le, ht.2.trans hz.right_lt⟩
  have hx : 0.723*ramp false z (p.right z) t = (1-z)*p.rate z - 0.723*(t-z) := by
    simp only [ramp, Bool.false_eq_true, ↓reduceIte]
    linarith only [he]
  rw [hx, one_mul]
  refine p.two_sides ht' ?_ (hz.right_present hl ht' ht.1.le ht.2.le)
  linarith only [hz.right_absent hl ht' ht.1.le, mul_le_mul_of_nonneg_left ht.1.le p.seed.pos.le,
    (mul_pos p.seed.pos (mul_pos (sub_pos.mpr hz.mem.2) (p.rate_mem z).1)).le]

theorem Crossing.right_coefficient (hz : p.Crossing z) :
    coeff p.m * p.F^2 * p.W ≤ 0.96*(1-z)^2 * p.rightFactor z^2 := by
  have hf := p.seed.pos
  have hw := p.W_pos
  have hp := sub_pos.mpr hz.mem.2
  have hn := mul_pos (pow_pos hf 2) hw
  rw [rightFactor]
  split
  · have he : 0.36 * p.F^2 * p.W * cutoff p.m ≤ (1-z)^2 := by
      have hm : cutoff p.m ≤ p.W := p.lower
      have hx := pow_le_pow_left₀ (by positivity) hz.remains 2
      linarith only [hx, mul_le_mul_of_nonneg_left hm hn.le]
    unfold coeff cutoff at *
    split at he <;> rename_i hx
    · rw [ite_eq_left hx]
      linarith only [he, hn]
    rw [ite_eq_right hx]
    linarith only [he, hn]
  rename_i he
  have hh := mul_le_mul hz.remains (not_le.mp he).le
    (mul_nonneg (by norm_num) hf.le) hp.le
  linarith only [hh, hn, mul_le_mul_of_nonneg_right (coeff_bounds p.m).2 hn.le]

theorem Crossing.right_charge (hz : p.Crossing z) (hl : 1-z ≤ 0.6*p.F) :
    coeff p.m * p.F^5 * p.m^2 * p.W ≤ 1.446*p.fee := by
  have he := hz.right_area hl
  unfold rate at he
  have hf := p.seed.pos
  linarith only [he, mul_le_mul_of_nonneg_right hz.right_coefficient
    (show 0 ≤ p.F^3*p.m^2 by positivity)]

/-- Uniform loss per unit of retained winning mass. -/
theorem charge_lower (p : Offer n) :
    coeff p.m * p.F^5 * p.m^2 * p.W ≤ 1.446*p.fee := by
  obtain ⟨z, hz⟩ := p.crossing
  rcases le_total (0.6*p.F) (1-z) with hl | hl
  · exact hz.left_charge hl
  exact hz.right_charge hl

end ProphetSeparation.WindowStrong.Offer
