module

public import ProphetSeparation.OneFlag.Game
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two branches of the scalar upper bound

The accepting branch crosses 16384 on step 9347. Integer comparisons
at three exponents certify this switch and the final two reward bounds.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.OneFlag

/-- Probability that all k ordinary offers are zero. -/
def phiMiss (k : ℕ) : ℝ := (1-phiR)^k

theorem miss_succ (k : ℕ) : phiMiss (k+1) = phiMiss k * (1-phiR) := pow_succ _ _

theorem miss_zero : phiMiss 0 = 1 := pow_zero _

private theorem lo (k a : ℕ)
    (h : a * 262144^k ≤ 262115^k * 10^12) : (a : ℝ) / 10^12 ≤ phiMiss k := by
  rw [phiMiss, show 1-phiR = (262115 : ℝ)/262144 by norm_num [phiR], div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private theorem hi (k a : ℕ)
    (h : 262115^k * 10^12 ≤ a * 262144^k) : phiMiss k ≤ (a : ℝ) / 10^12 := by
  rw [phiMiss, show 1-phiR = (262115 : ℝ)/262144 by norm_num [phiR], div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private theorem before : 355592505278 / 10^12 ≤ phiMiss 9346 := by
  simpa only [Nat.cast_ofNat] using lo 9346 355592505278 (by decide +kernel)

private theorem afterLo : 355553167423 / 10^12 ≤ phiMiss 9347 := by
  simpa only [Nat.cast_ofNat] using lo 9347 355553167423 (by decide +kernel)

private theorem afterHi : phiMiss 9347 ≤ 355553167424 / 10^12 := by
  simpa only [Nat.cast_ofNat] using hi 9347 355553167424 (by decide +kernel)

theorem all_miss : 26643754066 / 10^12 ≤ phiMiss 32768 := by
  simpa only [Nat.cast_ofNat] using lo 32768 26643754066 (by decide +kernel)

/-- Increment in the scalar bound when declining an ordinary success. -/
def phiD : ℝ := 1 + phiR/2

/-- Closed form of the branch that accepts an ordinary success. -/
def phiLeft (k : ℕ) : ℝ := 1 + (16384+phiD/phiR-1)*(1-phiMiss k)

/-- Both choices at an ordinary success are bounded by the next value. -/
def phiCap (k : ℕ) : ℝ :=
  if k ≤ 9347 then phiLeft k else phiLeft 9347 + ((k:ℝ)-9347)*phiD

theorem cap_zero : phiCap 0 = 1 := by simp [phiCap, phiLeft, miss_zero]

private theorem left_mono : Monotone phiLeft := by
  intro k j h
  have hm : phiMiss j ≤ phiMiss k :=
    pow_le_pow_of_le_one (sub_nonneg.mpr r_le) (sub_le_self _ r_pos.le) h
  unfold phiLeft
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _)
    (by norm_num [phiD, phiR]))

private theorem last_left : phiLeft 9346 ≤ 16384 := by
  unfold phiLeft phiD phiR
  linarith only [before]

private theorem first_right : 16384 ≤ phiLeft 9347 := by
  unfold phiLeft phiD phiR
  linarith only [afterHi]

private theorem accept (k : ℕ) :
    phiLeft (k+1) = phiD + phiR*16384 + (1-phiR)*phiLeft k := by
  rw [phiLeft, phiLeft, miss_succ]
  unfold phiD phiR
  ring

theorem cap_step (k : ℕ) :
    phiD + phiCap k ≤ phiCap (k+1) ∧ phiD + phiR*16384 + (1-phiR)*phiCap k ≤ phiCap (k+1) := by
  by_cases h : k < 9347
  · have hs : k ≤ 9346 := by omega
    rw [phiCap, ite_eq_left h.le, phiCap, ite_eq_left (show k+1 ≤ 9347 from h), accept]
    have ht := mul_le_mul_of_nonneg_left ((left_mono hs).trans last_left) r_pos.le
    exact ⟨by linarith only [ht], le_rfl⟩
  · have hk : (9347:ℝ) ≤ k := by exact_mod_cast (le_of_not_gt h)
    have he : phiCap k = phiLeft 9347 + ((k:ℝ)-9347)*phiD := by
      by_cases h' : k = 9347
      · subst k; simp [phiCap]
      · rw [phiCap, ite_eq_right (by omega)]
    have hb : 16384 ≤ phiCap k := by
      rw [he]
      exact first_right.trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hk) (by norm_num [phiD, phiR])))
    have hd : phiCap (k+1) = phiD + phiCap k := by
      rw [phiCap, ite_eq_right (by omega), he, Nat.cast_succ]
      ring
    rw [hd]
    exact ⟨le_rfl, by linarith only [mul_le_mul_of_nonneg_left hb r_pos.le]⟩

theorem cap_bound : phiCap 32767 ≤ 32768 * (1214784 / 1000000) := by
  rw [phiCap, ite_eq_right (by decide), Nat.cast_ofNat]
  unfold phiLeft phiD phiR
  linarith only [afterLo]

end ProphetSeparation.OneFlag
