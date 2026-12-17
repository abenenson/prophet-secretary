module

public import ProphetSeparation.WindowStrong.Pair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A potential for bounded shares

Taking the infimum over canonical chains suffices because `prepend`
allows one more step at its raw cost. The support inequality works directly
with this cost, even when it exceeds the mass of the step.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset


/-- Costs of canonical chains ending before the residual runs out. -/
def costs (h r : ℝ) := {z | ∃ k : ℕ, ∃ x ∈ Set.Icc (0:ℝ) 0.18,
    x+k*0.18 ≤ r ∧ chain h r k x = z}

/-- Minimum cost, expressed as an infimum so that no minimizer is needed. -/
def potential (h r : ℝ) := sInf (costs h r)

variable {h r b q y : ℝ}

theorem stop (h : ℝ) (hr : 0 ≤ r) : r ∈ costs h r := by
  exact ⟨0, 0, ⟨le_rfl, by norm_num⟩, by simpa using hr,
    by simp [chain, edge, blocks]⟩

theorem costs_bdd (hh : 0 ≤ h) (r : ℝ) : BddBelow (costs h r) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨k, x, hx, hr, rfl⟩
  have hp : 0 ≤ (k:ℝ)*0.18 := by positivity
  have he : 0 ≤ edge r x :=
    div_nonneg hx.1 (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2]))
  refine add_nonneg (by linarith only [hr]) (mul_nonneg hh (add_nonneg he ?_))
  refine sum_nonneg fun i hi ↦ ?_
  have hle : (i:ℝ) < k := by exact_mod_cast mem_range.mp hi
  exact div_nonneg (by norm_num) (mul_nonneg (by linarith only [hle, hr]) (by norm_num))

theorem potential_le (hh : 0 ≤ h) (hr : 0 ≤ r) : potential h r ≤ r :=
  csInf_le (costs_bdd hh r) (stop h hr)

theorem raw (hh : 0 ≤ h) (hb : b ∈ Set.Icc (0:ℝ) 0.18) (hr : b ≤ r) (hr' : r ≤ 1) :
    potential h r - potential h (r-b) ≤ h * edge r b := by
  rw [sub_le_comm]
  refine le_csInf ⟨_, stop h (sub_nonneg.mpr hr)⟩ ?_
  rintro _ ⟨k, x, hx, hs, rfl⟩
  obtain ⟨l, a, ha, ht, he⟩ := prepend hh hb hr' hx hs
  have hu : potential h r ≤ chain h r l a :=
    csInf_le (costs_bdd hh r) ⟨l, a, ha, ht, rfl⟩
  exact sub_le_iff_le_add'.mpr (hu.trans he)

theorem support (hh : 0 ≤ h) (hb : b ∈ Set.Icc (0:ℝ) 0.18)
    (hq : 0 ≤ q) (hy : 0 ≤ y) (he : h * (1-q) ≤ y * (1-0.36*b)) :
    ∃ p, Chain.Support (potential h) b q y p := by
  let a := h / (1-0.36*b)
  have hd : 0 < 1-0.36*b := by linarith [hb.2]
  have ha : 0 ≤ a := div_nonneg hh hd.le
  have hq' : a * (1-q) ≤ y := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    exact he
  have hr (r : ℝ) (hl : b ≤ r) (hu : r ≤ 1) :
      r * (potential h r - potential h (r-b)) ≤ a*b := by
    rcases (hb.1.trans hl).eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
      exact mul_nonneg ha hb.1
    refine (mul_le_mul_of_nonneg_left (raw hh hb hl hu) hz.le).trans_eq ?_
    unfold edge a
    field_simp
  rcases le_or_gt a y with hy' | hy'
  · refine ⟨0, hb.1, hq, le_rfl, by simp, ?_, by simp⟩
    intro _ m hl hu
    rcases (hb.1.trans hl).eq_or_lt with hz | hz
    · have hb' := le_antisymm (hl.trans hz.ge) hb.1
      simpa [hb'] using hy
    exact le_of_mul_le_mul_left ((hr m hl hu).trans
      (by rw [mul_comm m y]; exact mul_le_mul hy' hl hb.1 hy)) hz
  have hp := sub_pos.mpr hy'
  have hpos : 0 < q := by
    by_contra! hn
    linarith only [hy', hq', mul_nonpos_of_nonneg_of_nonpos ha hn]
  refine ⟨a-y, hb.1, hq, hp.le, fun _ ↦ hpos, fun he ↦ (hp.ne' he).elim, ?_⟩
  intro _ m hl hu
  have hm := hb.1.trans_lt hl
  have hd' := mul_pos hm hpos
  have hn := sub_pos.mpr hl
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn hd')
  rw [Real.log_div hn.ne' hd'.ne', Real.log_mul hm.ne' hpos.ne'] at hlog
  have hx : m * ((a-y) * ((m-b)/(m*q))) ≤ a*(m-b) := by
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hd']
    linarith only [mul_le_mul_of_nonneg_right
      (show a-y ≤ a*q by linarith only [hq']) (mul_pos hm hn).le]
  apply le_of_mul_le_mul_left _ hm
  linarith only [hr m hl.le hu, hx, mul_le_mul_of_nonneg_left hlog (mul_pos hm hp).le]

open Certificate

theorem knot_cost {j : ℕ} (hj : j ≤ 64) :
    0.7224 ≤ bound j * (1 - 0.7224 + 0.7224 * potential (j/64) 1) := by
  have hp : 0 < bound j := by
    have hz := certified hj (k := 0) (x := 0) (by decide) ⟨le_rfl, by norm_num⟩ (by norm_num)
    simp only [edge, blocks, sum_range_zero, zero_div, add_zero, mul_zero, Nat.cast_zero] at hz
    linarith only [hz]
  rw [← div_le_iff₀' hp, ← sub_le_iff_le_add', ← div_le_iff₀' (by norm_num : (0 : ℝ) < 0.7224)]
  refine le_csInf ⟨_, stop _ zero_le_one⟩ ?_
  rintro _ ⟨k, x, hx, hs, rfl⟩
  have hk : k ≤ 5 := by
    by_contra! hh
    have hk' : (6:ℝ) ≤ k := by exact_mod_cast hh
    linarith only [hk', hx.1, hs]
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 0.7224), sub_le_iff_le_add', div_le_iff₀' hp]
  exact certified hj hk hx hs

end ProphetSeparation.WindowStrong
