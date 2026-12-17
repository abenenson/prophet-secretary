module

public import ProphetSeparation.WindowStrong.Crossing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Lower bounds on the insertion premium

For long residual horizons we use a bound proportional to the square
of the survival floor. For shorter horizons the premium is proportional
to the remaining time. In each case the omitted-label cost is charged
at the root date.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong.Offer

open Finset

open Date Wait
open Set (Icc Ico Ioo)

variable {n : ℕ} {p : Offer n} {z t : ℝ}

variable (p)

/-- Coefficient for an interval before the root. -/
def leftFactor (z : ℝ) : ℝ := if 0.95 ≤ 1-z then 0.034 else 0.028

/-- Premium lower bound at an early root. -/
def quota (z : ℝ) : ℝ := leftFactor z * p.F^2*p.m

/-- Coefficient for an interval after the root. -/
def rightFactor (z : ℝ) : ℝ := if 1-z ≤ 0.1*p.F then 0.059 else 0.018

/-- Margin per unit time at a late crossing. -/
def rate (z : ℝ) : ℝ := p.rightFactor z * p.F*p.m

variable {p}

theorem drift_cost (p : Offer n) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    0.0704*p.F*(r*(1-r))*p.m ≤
      p.d*p.F*r*(1-r)*target^2*moment p.I p.w p.j/2 := by
  have hf := p.seed.pos
  have hm := p.core.lo
  have hp := mul_nonneg hr (sub_nonneg.mpr hu)
  have hk : 0.0704 ≤ p.d*target^2/2 := by
    linarith only [mul_le_mul p.tight.drift (pow_le_pow_left₀ (by norm_num) target_lo.le 2)
      (sq_nonneg _) p.tight.rate]
  have hl : 0 ≤ p.m := by linarith
  have hd := mul_le_mul hk p.core.second hl (le_trans (by norm_num) hk)
  linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hf.le hp)]

theorem Crossing.premium (hz : p.Crossing z) {r c : ℝ}
    (hr : 0 < r) (hrf : r ≤ p.F) (hrz : r ≤ 1-z)
    (hgap : gap p.I p.d p.a p.O z ≤ c*p.F^2) :
    0.0704*p.F*(r*(1-r))*p.m - (0.00000000021 + 2*c)*p.F^2 ≤ p.extra z := by
  have hr' : r ≤ 1 := hrf.trans (p.seed.upper.trans (by norm_num))
  have hrho : rho ≤ 0.00000000021*p.F^2 := by
    unfold rho
    linarith only [pow_le_pow_left₀ (by norm_num) p.seed.lower.le 2]
  have he := cross_seed p.j p.credits p.seed.expiry p.tight.rate (notMem_erase p.j p.U)
    hz.mem hr hrf hrz
  refine le_trans ?_ he
  linarith only [p.drift_cost hr.le hr', hgap, hrho, mul_le_of_le_one_left rho_pos.le hr',
    mul_le_of_le_one_left (gap_nn p.I p.d p.a p.O (Set.Ico_subset_Icc_self hz.mem)) hr']

theorem Crossing.long_root (hz : p.Crossing z) (hl : 0.6*p.F ≤ 1-z) : p.A z = p.x := by
  rcases hz.cases with he | he
  · exact he
  have ht : 1-z = 0.6*p.F*p.W := by rw [he, T, terminalDate, sub_sub_cancel]
  linarith only [hl, ht, mul_le_mul_of_nonneg_left p.W_le p.seed.pos.le, p.seed.pos]

theorem Crossing.long_premium (hz : p.Crossing z) (hl : 0.6*p.F ≤ 1-z) :
    p.quota z ≤ p.extra z := by
  let r := min p.F (1-z)
  have hf := p.seed.pos
  have hb := p.seed.upper
  have hr : 0.6*p.F ≤ r := le_min (by linarith) hl
  have hu : r ≤ p.F := min_le_left _ _
  have ht : 0.016 ≤ z := by linarith only [hz.start]
  have hg : gap p.I p.d p.a p.O z ≤ 0.0000157*p.F^2 :=
    omitted_gap p.seed p.ne (Set.Ico_subset_Icc_self hz.mem) (p := 0.014) (by norm_num)
      (p.seed.gone_mid p.i p.tight ht) (p.seed.gone_mid p.j p.tight ht) (by norm_num)
  have he := hz.premium (show 0 < r by linarith) hu (min_le_right _ _) hg
  have hm : 0 < p.m := lt_of_lt_of_le (by norm_num) p.core.lo
  have hx := mul_le_mul_of_nonneg_right p.core.lo (sq_nonneg p.F)
  unfold quota leftFactor
  refine le_trans ?_ he
  split
  · rename_i h
    have ht' : r = p.F := min_eq_left (by linarith)
    rw [ht']
    linarith only [hx, sq_nonneg p.F, mul_le_mul_of_nonneg_right hb
      (show 0 ≤ p.F^2*p.m by positivity)]
  have hv : 0.42*p.F ≤ r*(1-r) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right hb hf.le,
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hr), hr]
  linarith only [hx, sq_nonneg p.F, mul_le_mul_of_nonneg_right hv (mul_pos hf hm).le]

theorem Crossing.short_premium (hz : p.Crossing z) (hl : 1-z ≤ 0.6*p.F) :
    (if 1-z ≤ 0.1*p.F then (0.066:ℝ) else 0.048) * p.F*(1-z)*p.m ≤ p.extra z := by
  have hf := p.seed.pos
  have hu : 1-z ≤ p.F := by linarith only [hl, hf]
  have hp := sub_pos.mpr hz.mem.2
  have he := hz.premium hp hu le_rfl
    (late_gap p.seed p.ne (Set.Ico_subset_Icc_self hz.mem) hl)
  have hx : 0.0018*p.F ≤ 1-z := by
    linarith only [hz.remains, mul_le_mul_of_nonneg_left p.W_floor hf.le]
  have hm : 0 < p.m := lt_of_lt_of_le (by norm_num) p.core.lo
  have hb : 0.0018*0.029*p.F^2 ≤ p.F*(1-z)*p.m := by
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul hx p.core.lo (by norm_num) hp.le) hf.le]
  refine le_trans ?_ he
  have hnn := mul_pos (mul_pos hf hp) hm
  split
  · rename_i hv
    have hu' : 1-z ≤ 0.05 := by linarith only [hv, p.seed.upper]
    linarith only [hb, sq_nonneg p.F, mul_le_mul_of_nonneg_right hu' hnn.le]
  have hu' : 1-z ≤ 0.3 := by linarith only [hl, p.seed.upper]
  linarith only [hb, sq_nonneg p.F, mul_le_mul_of_nonneg_right hu' hnn.le]

theorem Crossing.gone_fraction (hz : p.Crossing z) {c : ℝ} (hc : 0 ≤ c)
    (hl : 1-z ≤ c*p.F) : (1-c)*p.S z ≤ p.D z := by
  have he : p.F ≤ p.S z := p.seed.survive_floor _ (Set.Ico_subset_Icc_self hz.mem)
  linarith only [p.survival z, hl, mul_le_mul_of_nonneg_left he hc]

theorem Crossing.short_margin (hz : p.Crossing z) (hl : 1-z ≤ 0.6*p.F) :
    (1-z)*p.rate z ≤ p.rejected z := by
  have hf := p.seed.pos
  have hp := sub_pos.mpr hz.mem.2
  have hm : 0 < p.m := lt_of_lt_of_le (by norm_num) p.core.lo
  have hd := (gone_mem p.I p.a p.j hz.mem.1).1
  have hs : 0 < p.S z := survive_pos p.I p.a p.j hz.mem
  rcases hz.cases with he | he
  · have ht := hz.short_premium hl
    rw [hz.root he] at ht
    unfold rate rightFactor rejected
    split
    · rename_i hv
      rw [ite_eq_left hv] at ht
      have hn := nonneg_of_mul_nonneg_right (le_trans (by positivity) ht) hs
      linarith only [ht, mul_le_mul_of_nonneg_right
        (hz.gone_fraction (by norm_num : (0:ℝ) ≤ 0.1) hv) hn,
        (mul_pos (mul_pos hf hp) hm).le]
    rename_i hv
    rw [ite_eq_right hv] at ht
    have hn := nonneg_of_mul_nonneg_right (le_trans (by positivity) ht) hs
    linarith only [ht, mul_le_mul_of_nonneg_right
      (hz.gone_fraction (by norm_num : (0:ℝ) ≤ 0.6) hl) hn,
      (mul_pos (mul_pos hf hp) hm).le]
  have ht : 0.06*p.F*p.W ≤ p.absent z := by
    rw [he]
    exact terminal p.i p.x p.seed p.tight p.credits p.ne p.W_floor p.cheap
  have he' : 1-z = 0.6*p.F*p.W := by rw [he, T, terminalDate, sub_sub_cancel]
  have hb : 0.1*(1-z) ≤ p.absent z := by linarith only [he', ht]
  have hx : p.F - (1-z) ≤ p.D z := p.seed.gone_floor _ (Set.Ico_subset_Icc_self hz.mem)
  have hy := mul_le_mul_of_nonneg_right p.core.hi (mul_pos hp hf).le
  rw [rejected, rate, rightFactor]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hd)
  split
  · rename_i hv
    linarith only [hy, mul_le_mul_of_nonneg_right hx hp.le, mul_le_mul_of_nonneg_right hv hp.le,
      (mul_pos hp hf).le]
  linarith only [hy, mul_le_mul_of_nonneg_right hx hp.le, mul_le_mul_of_nonneg_right hl hp.le,
    (mul_pos hp hf).le]

end ProphetSeparation.WindowStrong.Offer
