module

public import ProphetSeparation.Online.Phase.Bands
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset PolyMemory
open scoped BigOperators

namespace Phase


def ceiling (η : ℝ) := 3+2*(phaseLimit η:ℝ)
def pitch (η : ℝ) (j : ℕ) := tolerance η * 2^j / (4*((depth η:ℝ)+1))

structure Accuracy (η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1/100

variable {η : ℝ}
namespace Accuracy
variable (a : Accuracy η)
include a

theorem unit : η ≤ 1 := by linarith [a.small]

theorem inv : 100 ≤ 1/η := Scan.large a.pos a.small

theorem tol : 0 < tolerance η := by
  have := a.pos
  unfold tolerance
  positivity

omit a in
theorem tol_le : tolerance η ≤ η^2 := by
  unfold tolerance
  exact div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (depth η)])

omit a in
theorem depth_lo : (1/η)^16 ≤ (2:ℝ)^depth η := by
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _

theorem deep : 0 < depth η := by
  by_contra! h
  have hh := (depth_lo (η := η))
  rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) a.inv 16
  linarith

theorem tiny_le : tiny (depth η) ≤ η^16 := by
  rw [tiny,div_le_iff₀ (by positivity : 0 < (2:ℝ)^depth η)]
  have := a.pos
  exact (by field_simp;norm_num : (1:ℝ) ≤ η^16*(1/η)^16).trans
    (mul_le_mul_of_nonneg_left (depth_lo (η := η)) (by positivity))

private theorem short : (Nat.clog 2 ⌈1/η⌉₊ : ℝ) ≤ 2*(1/η) := by
  refine le_trans (Nat.cast_le.mpr (Nat.clog_le_of_le_pow
    (Nat.lt_two_pow_self (n := ⌈1/η⌉₊)).le)) ?_
  linarith [a.inv,Nat.ceil_lt_add_one (show 0 ≤ 1/η by linarith [a.inv])]

theorem depth_hi : (depth η:ℝ) ≤ 32*(1/η) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) ⌈1/η⌉₊
  have hx : 1/η ≤ (2:ℝ)^Nat.clog 2 ⌈1/η⌉₊ :=
    (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hd : depth η ≤ Nat.clog 2 ⌈1/η⌉₊ * 16 := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.ceil_le]
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith [a.inv]) hx _
  have h' := Nat.cast_le (α := ℝ) |>.mpr hd
  push_cast at h'
  linarith [a.short]

theorem phase_hi : (phaseLimit η:ℝ) ≤ 100*(1/η)^2 := by
  have hx : (⌈2/η⌉₊:ℝ) ≤ 3*(1/η) := by
    have := a.pos
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2/η by positivity),a.inv,
      show 2/η = 2*(1/η) by ring]
  have hu : 8 + 10*(⌈2/η⌉₊:ℝ) ≤ 40*(1/η) := by linarith [a.inv]
  unfold phaseLimit
  push_cast
  nlinarith only [mul_le_mul hu a.short (by positivity) (by linarith [a.inv]),a.inv]

theorem pitch_pos (j) : 0 < pitch η j := by
  unfold pitch
  have := a.tol
  positivity

theorem cuts (j) : 1/pitch η j ≤ 4*((depth η:ℝ)+1)/tolerance η := by
  have h := a.tol
  rw [pitch,div_div_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_left (by positivity) h
    (le_mul_of_one_le_right h.le (one_le_pow₀ (by norm_num)))

theorem packable : (depth η:ℝ)*(4*((depth η:ℝ)+1)/tolerance η) <
    2^(2*depth η) := by
  let v := 1/η
  have hv : 100 ≤ v := a.inv
  have hp : 0 < v := by linarith
  have hg : (depth η:ℝ) ≤ 32*v := a.depth_hi
  have hh : (depth η:ℝ)+1 ≤ 33*v := by linarith
  have hi : (depth η:ℝ)+12 ≤ 44*v := by linarith
  have he : 4*((depth η:ℝ)+1)/tolerance η =
      4*((depth η:ℝ)+1)*(10^6*((depth η:ℝ)+12))*v^2 := by
    have := a.pos
    unfold tolerance v;field_simp
  rw [he]
  refine lt_of_le_of_lt (b := 32*v*(4*(33*v)*(10^6*(44*v))*v^2)) ?_ ?_
  · gcongr
  have hw : (10:ℝ)^12 ≤ v^11 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hv 11)
    norm_num
  have h2 := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ v^5)
  have h3 : v^16 ≤ 2^(2*depth η) :=
    (depth_lo (η := η)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  exact lt_of_lt_of_le (by linarith only [h2,show 0 < v^5 by positivity]) h3


theorem top (j : ℕ) : ⌊ceiling η / pitch η j⌋₊ + 2 ≤ alphabet η := by
  have hp := a.pitch_pos j
  have hq : 0 ≤ ceiling η := by unfold ceiling; positivity
  unfold alphabet
  apply Nat.add_le_add_right
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (Nat.floor_le (div_nonneg hq hp.le)).trans (le_trans ?_ (Nat.le_ceil _))
  have h := mul_le_mul_of_nonneg_left (a.cuts j) hq
  simp only [div_eq_mul_inv] at h ⊢
  unfold ceiling at h ⊢
  linarith only [h]

theorem error_sum :
    (phaseLimit η:ℝ)*(34+10*tolerance η*ceiling η)*tiny (depth η) ≤ η^2 := by
  have hp := a.pos
  have hs : 10*tolerance η*ceiling η ≤ 2100 := by
    have hl := a.phase_hi
    have he : η^2*(1/η)^2 = 1 := by field_simp
    have ht : 0 ≤ ceiling η := by unfold ceiling; positivity
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left tol_le (by norm_num : (0:ℝ) ≤ 10)) ht) ?_
    unfold ceiling
    nlinarith only [a.unit,hp,he,mul_le_mul_of_nonneg_left hl (sq_nonneg η)]
  have ht := a.tol
  have hb : 0 ≤ ceiling η := by unfold ceiling;positivity
  refine le_trans (b := 100*(1/η)^2*(34+2100)*η^16) ?_ ?_
  · have hξ := tiny_pos (depth η)
    gcongr
    · exact a.phase_hi
    · exact a.tiny_le
  have hi := pow_le_pow_left₀ hp.le a.small 12
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  have hm : η^2*(100*(1/η)^2*(34+2100)*η^16) = 213400*η^16 := by field_simp; ring
  rw [hm]
  linarith only [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ η^4),
    show 0 ≤ η^4 by positivity]

omit a in
theorem tolerances :
    2*tolerance η*depth η + 40*tolerance η ≤ η^2 := by
  have hd : (0:ℝ) ≤ depth η := Nat.cast_nonneg _
  unfold tolerance
  field_simp
  linarith only [sq_nonneg η,mul_nonneg (sq_nonneg η) hd]

end Accuracy

theorem tests_eq (η : ℝ) : (tests η : ℝ) = 200*((depth η:ℝ)+1) := by
  unfold tests;push_cast;rfl

theorem tests_ge (η : ℝ) : (4:ℝ) ≤ tests η := by
  rw [tests_eq]
  linarith [Nat.cast_nonneg (α := ℝ) (depth η)]

theorem exp_tiny (a : Accuracy η) :
    Real.exp (1-(tests η:ℝ)/8) ≤ tiny (depth η) := by
  refine le_trans ?_ (union_tiny (tests_eq η).ge)
  exact le_mul_of_one_le_left (Real.exp_pos _).le (by
    have h : (1:ℝ) ≤ depth η := by exact_mod_cast a.deep
    linarith)


end Phase

end ProphetSeparation.Online
