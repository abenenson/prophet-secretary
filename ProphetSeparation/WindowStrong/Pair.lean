module

public import ProphetSeparation.WindowStrong.Tangent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Two-step compression of clock costs

The direct comparison below transfers mass from step one to step two.
When the resulting first step is no bigger than either original step
the cost decreases. This works in both orders of the two steps.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset


variable {r a b c e : ℝ}

private theorem pair_bound (ha : a ∈ Set.Icc (0:ℝ) 0.18)
    (hb : b ∈ Set.Icc (0:ℝ) 0.18) (hr : a+b ≤ r) (hr' : r ≤ 1)
    (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) :
    r * (1-0.36*a) * (1-0.36*c) * ((r-a) - b*(1-0.36*(a+b-c))) ≤
      (r-a)*(r-c)*(1-0.36*b)*(1-0.36*(a+b-c)) := by
  have h0 := ha.1
  have h1 := hb.1
  have hp : 0 ≤ r := by linarith
  have hpa : 0 ≤ r-a := by linarith
  have hpc : 0 ≤ r-c := by linarith
  have hd : 0 ≤ b-c := sub_nonneg.mpr hcb
  have hA : 0 ≤ 1-0.36*a := by linarith [ha.2]
  have hC : 0 ≤ 1-0.36*c := by linarith [ha.2]
  have ha' : (r-a)*(r-c) ≤ (1-0.36*a)*r :=
    mul_le_mul (by linarith) (by linarith) hpc hA
  have hc' : (r-a)*(r-c) ≤ r*(1-0.36*c) :=
    mul_le_mul (by linarith) (by linarith) hpc hp
  have hmain : 0 ≤ a*c*(1-0.36*r) + r*(b-c)*(0.28-0.36*(a+b)) := by
    have h2 : 0 ≤ 1-0.36*r := by linarith
    have h3 : 0 ≤ 0.28-0.36*(a+b) := by linarith [ha.2, hb.2]
    positivity
  linarith only [mul_nonneg (mul_nonneg hA hC) hmain,
    mul_le_mul_of_nonneg_right ha' (mul_nonneg hd hC),
    mul_le_mul_of_nonneg_right hc' (mul_nonneg hd hA),
    mul_nonneg (mul_nonneg hpa hpc) (sq_nonneg (b-c))]

/-- Pushing the second step up to capacity or eliminating the first step
cannot increase total slope. -/
theorem pair_le (ha : a ∈ Set.Icc (0:ℝ) 0.18)
    (hb : b ∈ Set.Icc (0:ℝ) 0.18) (hr : a+b ≤ r) (hr' : r ≤ 1)
    (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (he : e = a+b-c) :
    edge r c + edge (r-c) e ≤ edge r a + edge (r-a) b := by
  subst e
  rcases hb.1.eq_or_lt with h | h
  · have h' := le_antisymm (hcb.trans h.ge) hc
    simp [← h, h', edge]
  have h0 : 0 < r := by linarith [ha.1]
  have h1 : 0 < r-a := by linarith
  have h2 : 0 < r-c := by linarith
  have hA : 0 < 1-0.36*a := by linarith [ha.2]
  have hB : 0 < 1-0.36*b := by linarith [hb.2]
  have hC : 0 < 1-0.36*c := by linarith [ha.2]
  have hE : 0 < 1-0.36*(a+b-c) := by linarith [ha.2, hb.2]
  have hx := mul_le_mul_of_nonneg_right (pair_bound ha hb hr hr' hc hca hcb)
    (sub_nonneg.mpr hca)
  have hC' : 0 < 1-c*0.36 := by linarith
  unfold edge
  field_simp
  linarith only [hx]

/-- Cost of a partial edge, `k` full edges and stopping at the remaining mass. -/
def chain (h r : ℝ) (k : ℕ) (x : ℝ) :=
  r - k*0.18 - x + h * (edge r x + blocks (r-x) k)

theorem blocks_front (r : ℝ) (k : ℕ) :
    blocks r (k+1) = edge r 0.18 + blocks (r-0.18) k := by
  rw [blocks, sum_range_succ', add_comm, Nat.cast_zero, zero_mul, sub_zero]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ ↦ ?_)
  push_cast
  rw [show r - (i+1:ℝ)*0.18 = r-0.18-i*0.18 by ring]

/-- Compress from the tail. At most one partial step has to be combined
with the new head. -/
theorem prepend {h : ℝ} (hh : 0 ≤ h) (ha : a ∈ Set.Icc (0:ℝ) 0.18)
    (hr : r ≤ 1) {k : ℕ} (hb : b ∈ Set.Icc (0:ℝ) 0.18) (ht : b+k*0.18 ≤ r-a) :
    ∃ l : ℕ, ∃ x ∈ Set.Icc (0:ℝ) 0.18, x+l*0.18 ≤ r ∧
      chain h r l x ≤ h*edge r a + chain h (r-a) k b := by
  have hk : 0 ≤ (k:ℝ)*0.18 := by positivity
  have he : a+b ≤ r := by linarith only [ht, hk]
  rcases le_total (a+b) 0.18 with hl | hl
  · have hp := pair_le ha hb he hr le_rfl ha.1 hb.1 (sub_zero (a+b)).symm
    simp only [edge, zero_div, zero_add, sub_zero] at hp
    refine ⟨k, a+b, ⟨add_nonneg ha.1 hb.1, hl⟩, by linarith only [ht], ?_⟩
    unfold chain edge
    rw [sub_add_eq_sub_sub r a b]
    linarith only [mul_le_mul_of_nonneg_left hp hh]
  have hc : a+b-0.18 ≤ a := by linarith [hb.2]
  have hp := pair_le ha hb he hr (sub_nonneg.mpr hl) hc (by linarith [ha.2])
    (show 0.18 = a+b-(a+b-0.18) by ring)
  refine ⟨k+1, a+b-0.18, ⟨sub_nonneg.mpr hl, hc.trans ha.2⟩, ?_, ?_⟩
  · push_cast
    linarith only [ht]
  rw [chain, chain, blocks_front, show r-(a+b-0.18)-0.18 = r-a-b by ring]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hp hh]

end ProphetSeparation.WindowStrong
