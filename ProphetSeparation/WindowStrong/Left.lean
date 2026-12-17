module

public import ProphetSeparation.WindowStrong.Triangle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The left interval at a long-horizon crossing

The width uses only the premium lower bound. We retain survival at the
root in the height estimate to cover the middle range of dates.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong.Offer

open Finset

open Date Wait
open Set (Icc Ico Ioo)

variable {n : ℕ} {p : Offer n} {z t : ℝ}

variable (p)

/-- Left endpoint of the integration interval. -/
def left (z : ℝ) := z - (1-z)*p.quota z/0.723

variable {p}

theorem leftFactor_mem (z : ℝ) : leftFactor z ∈ Ico (0:ℝ) 0.035 ∧
    0.028 ≤ leftFactor z ∧ leftFactor z ≤ 0.034 := by
  unfold leftFactor
  split <;> norm_num

theorem mass_pos (p : Offer n) : 0 < p.m := lt_of_lt_of_le (by norm_num) p.core.lo

theorem quota_pos (p : Offer n) (z : ℝ) : 0 < p.quota z := by
  have he : 0 < leftFactor z := lt_of_lt_of_le (by norm_num) (leftFactor_mem z).2.1
  exact mul_pos (mul_pos he (pow_pos p.seed.pos 2)) p.mass_pos

theorem Crossing.left_le (hz : p.Crossing z) : p.left z ≤ z :=
  sub_le_self _ (div_nonneg (mul_pos (sub_pos.mpr hz.mem.2) (p.quota_pos z)).le (by norm_num))

theorem Crossing.width (hz : p.Crossing z) : z-p.left z ≤ 0.01176*p.m := by
  have ht := leftFactor_mem z
  have hf := pow_le_pow_left₀ p.seed.pos.le p.seed.upper 2
  have he : p.quota z ≤ 0.0085*p.m := by
    unfold quota
    have hu := mul_le_mul ht.2.2 hf (sq_nonneg p.F) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hu p.mass_pos.le]
  rw [left, sub_sub_cancel, div_le_iff₀ (by norm_num)]
  linarith only [he, p.mass_pos, mul_le_of_le_one_left (p.quota_pos z).le
    (sub_le_self 1 hz.mem.1)]

theorem Crossing.left_floor (hz : p.Crossing z) : 0.0075 ≤ p.left z := by
  linarith only [hz.width, hz.start, p.core.hi]

theorem Crossing.left_zero (hz : p.Crossing z) : 0 ≤ p.left z :=
  le_trans (by norm_num) hz.left_floor

theorem Crossing.left_absent (hz : p.Crossing z) (hl : 0.6*p.F ≤ 1-z)
    (ht : t ∈ Ico (0:ℝ) 1) (htz : t ≤ z) :
    (1-z)*p.quota z - 0.723*(z-t) ≤ p.S z*(1-z)*p.absent t := by
  have hp := (p.gone_limit hz.mem).1
  have hq := hz.long_premium hl
  rw [hz.root (hz.long_root hl), absent] at hq
  have hnn := nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right ((p.quota_pos z).le.trans hq) hp) (p.stock_nn hz.mem)
  have he : p.quota z ≤ p.S z * (p.Z t * (p.x-p.B z)) :=
    hq.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (p.stock_anti ht hz.mem htz) hnn) hp.le)
  have hs : p.S z*p.Z t ≤ 1 := (mul_le_of_le_one_left (p.stock_nn ht).le
    (p.gone_limit hz.mem).2).trans (p.stock_le ht)
  have hx : (1-z)*(p.B t-p.B z) ≤ 0.723*(z-t) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left htz 1)
      (sub_nonneg.mpr (p.B_anti ht hz.mem htz))).trans (p.B_drop ht.1 hz.mem.2 htz)
  have hy := mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hz.mem.2.le)
    (sub_nonneg.mpr (p.B_anti ht hz.mem htz))) hs
  unfold absent
  linarith only [hy, hx, mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hz.mem.2.le)]

theorem Crossing.left_present (hz : p.Crossing z) (hl : 0.6*p.F ≤ 1-z)
    (ht : t ∈ Ico (0:ℝ) 1) (htz : t ≤ z) :
    p.D (p.left z) * p.quota z ≤ p.S z * p.present t := by
  have hq := hz.long_premium hl
  rw [hz.root (hz.long_root hl)] at hq
  have hp := (p.gone_limit hz.mem).1
  have hn := nonneg_of_mul_nonneg_right ((p.quota_pos z).le.trans hq) hp
  have he : 0 ≤ p.present z :=
    (mul_nonneg (p.gone_nn hz.mem.1) hn).trans hz.pending
  have hy : 0 ≤ p.P z-p.x := nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right he (sub_pos.mpr hz.mem.2)) (p.stock_nn hz.mem)
  have hv : p.present z ≤ p.present t :=
    mul_le_mul (sub_le_sub_left htz 1)
      (mul_le_mul (p.stock_anti ht hz.mem htz) (sub_le_sub (p.P_anti ht hz.mem htz) le_rfl)
        hy (p.stock_nn ht).le) (mul_nonneg (p.stock_nn hz.mem).le hy) (sub_nonneg.mpr ht.2.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hz.pending.trans hv) hp.le)
  rw [rejected, mul_left_comm (p.S z)]
  exact mul_le_mul (p.gone_mono hz.left_le) hq (p.quota_pos z).le (p.gone_nn hz.mem.1)

theorem Crossing.left_area (hz : p.Crossing z) (hl : 0.6*p.F ≤ 1-z) :
    p.D (p.left z)*(1-z)*p.quota z^2 ≤ 1.446*p.S z*p.fee := by
  have hp := sub_pos.mpr hz.mem.2
  have hS := (p.gone_limit hz.mem).1
  have hD := p.gone_nn hz.left_zero
  have he : 0.723*(z-p.left z) = (1-z)*p.quota z := by unfold left; ring
  have hi : p.D (p.left z)*(0.723*(z-p.left z))^2 ≤
      1.446*(p.S z*(1-z))*p.fee := by
    refine p.triangle true hz.left_zero hz.left_le hz.mem.2.le (mul_pos hS hp) fun t ht ↦ ?_
    have ht' : t ∈ Ico (0:ℝ) 1 := ⟨hz.left_zero.trans ht.1.le, ht.2.trans hz.mem.2⟩
    rw [ramp, ite_eq_left rfl]
    refine p.scaled_sides ht' (mul_pos hS hp) ?_ ?_
    · have hb : 0.723*(t-p.left z) ≤ p.S z*(1-z)*p.absent t := by
        linarith only [he, hz.left_absent hl ht' ht.2.le]
      rw [rejected, mul_left_comm (p.S z*(1-z))]
      exact mul_le_mul (p.gone_mono ht.1.le) hb
        (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.1.le)) (p.gone_nn ht'.1)
    linarith only [mul_le_mul_of_nonneg_left (hz.left_present hl ht' ht.2.le) hp.le,
      mul_le_mul_of_nonneg_left ht.2.le hD, congrArg (p.D (p.left z) * ·) he]
  rw [he] at hi
  apply le_of_mul_le_mul_left _ hp
  linarith only [hi]

theorem Crossing.left_ratio (hz : p.Crossing z) (hl : 0.6*p.F ≤ 1-z)
    (hs : 1-z < 0.95) : 0.029*p.F * p.S z ≤ p.D (p.left z)*(1-z) := by
  have hw : z-p.left z ≤ 0.01 := by linarith only [hz.width, p.core.hi]
  have hu : p.D z ≤ p.D (p.left z)+0.01 := by
    have he : p.D z - p.D (p.left z) ≤ z-p.left z :=
      (gone_diff p.I p.a p.j hz.left_le).2
    linarith only [hw, he]
  have hd : 0.034*p.F ≤ p.D (p.left z) :=
    p.seed.gone_late p.j p.tight (by linarith only [hw, hs])
  have hf := p.seed.pos
  have he := mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ 1-z-0.029*p.F by linarith only [hl, hf])
  rw [p.survival]
  linarith only [he, mul_le_mul_of_nonneg_left hu hf.le,
    mul_le_mul_of_nonneg_left hl hf.le, mul_le_mul_of_nonneg_left p.seed.lower.le hf.le,
    sq_nonneg p.F]

theorem Crossing.left_coefficient (hz : p.Crossing z) (hl : 0.6*p.F ≤ 1-z) :
    coeff p.m * p.F * p.S z ≤ p.D (p.left z)*(1-z)*leftFactor z^2 := by
  have hf := p.seed.pos
  have hs := p.gone_limit hz.mem
  have hD := p.gone_nn hz.left_zero
  unfold leftFactor
  split
  · rename_i he
    refine le_trans (mul_le_of_le_one_right (mul_nonneg (coeff_bounds p.m).1.le hf.le) hs.2) ?_
    have hx := mul_le_mul_of_nonneg_left he hD
    unfold coeff
    split
    · rename_i ht
      have hy : 0.016 ≤ p.left z := by linarith only [hz.width, hz.start, ht]
      have hd : 0.014*p.F ≤ p.D (p.left z) := p.seed.gone_mid p.j p.tight hy
      linarith only [hd, hf, hx]
    have hd : 0.006*p.F ≤ p.D (p.left z) := p.seed.gone_start p.j p.tight hz.left_floor
    linarith only [hd, hf, hx]
  rename_i he
  have hu := mul_le_mul_of_nonneg_right (coeff_bounds p.m).2 (mul_pos hf hs.1).le
  linarith only [hu, hz.left_ratio hl (not_le.mp he), (mul_pos hf hs.1).le]

theorem Crossing.left_charge (hz : p.Crossing z) (hl : 0.6*p.F ≤ 1-z) :
    coeff p.m * p.F^5 * p.m^2 * p.W ≤ 1.446*p.fee := by
  have hf := p.seed.pos
  have hm := p.mass_pos
  have hc := (coeff_bounds p.m).1
  refine le_trans (mul_le_of_le_one_right (by positivity) p.W_unit) ?_
  apply le_of_mul_le_mul_left _ (p.gone_limit hz.mem).1
  have he := hz.left_area hl
  unfold quota at he
  linarith only [he, mul_le_mul_of_nonneg_right (hz.left_coefficient hl)
    (show 0 ≤ p.F^4*p.m^2 by positivity)]

end ProphetSeparation.WindowStrong.Offer
