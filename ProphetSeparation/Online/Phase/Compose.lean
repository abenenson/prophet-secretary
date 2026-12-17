module

public import ProphetSeparation.Online.Phase.Stages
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


variable {n b l p r : ℕ} {η : ℝ}

namespace Market

variable (m : Market n)

def window (η : ℝ) (r : ℕ) :=
  ∑ j ∈ range (depth η), m.avg (left n (r+1+j))

def bound (η : ℝ) (p r : ℕ) := η^2 + 2*tolerance η*m.window η r +
    ((p:ℝ)-r)*(34+10*tolerance η*ceiling η)*tiny (depth η)

theorem avg_mem (k : ℕ) : m.avg k ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : (slice (Fin n) k).Nonempty
  · exact ⟨expect_nonneg fun S _ ↦ (m.val_mem _).1,
      (expect_le_expect fun S _ ↦ (m.val_mem S).2).trans_eq (expect_const h _)⟩
  · simp [avg,not_nonempty_iff_eq_empty.mp h]

theorem settle (r) :
    m.bound η p (r+1) + (m.varianceFee η (left n (r+1)) + overflowFee η) = m.bound η p r := by
  let f (j : ℕ) := m.avg (left n (r+1+j))
  have h : m.window η (r+1) - m.window η r =
      m.avg (left n (r+1)/2^depth η) - m.avg (left n (r+1)) := by
    have he := sum_range_sub f (depth η)
    rw [sum_sub_distrib] at he
    simpa only [window,f,add_right_comm (r+1) 1,← add_assoc,add_zero,left_add n (r+1) (depth η)]
      using he
  unfold bound varianceFee overflowFee
  push_cast
  linarith only [congrArg (fun x ↦ tolerance η*x) h]

theorem entry (s : Schedule η n p) :
    m.bound η p 0 + 40*tolerance η ≤ 3*η^2 := by
  have hw : m.window η 0 ≤ depth η :=
    (sum_le_sum fun j _ ↦ (m.avg_mem _).2).trans_eq (by simp)
  have ht := s.toAccuracy.tol
  have hs : (p:ℝ) ≤ phaseLimit η := Nat.cast_le.mpr s.size
  have hB : 0 ≤ ceiling η := by unfold ceiling;positivity
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
    (show 0 ≤ 34+10*tolerance η*ceiling η by positivity)) (tiny_pos (depth η)).le
  unfold bound
  push_cast
  linarith only [hp,s.toAccuracy.error_sum,Accuracy.tolerances (η := η),
    mul_le_mul_of_nonneg_left hw ht.le]

/-- Rank telescoping. Each boundary charges the next depth-many entries
of the halving sequence. All later contributions cancel. -/
theorem compose (s : Schedule η n p)
    {R : Record (Fin n) b} {q : Fin l → ℝ}
    (hR : ∀ r < p, reads R (m.label s.toAccuracy r) (m.fits s.toAccuracy r))
    (hq : ∀ r < p, ∃ j, q j = m.floorZ η r)
    (h : m.ready R q η (left n p) 2 (η^2)) :
    m.ready R q η n (2+p) (m.bound η p 0) := by
  have go (r) (hr : r ≤ p) : m.ready R q η (left n r) (2+((p:ℝ)-r)) (m.bound η p r) := by
    induction hr using Nat.decreasingInduction with
    | self =>
      obtain ⟨U,D,hu,hd,hp,he⟩ := h
      rw [sub_self,add_zero]
      refine ⟨U,D,hu,hd,hp,he.trans ?_⟩
      have hw : 0 ≤ m.window η p := sum_nonneg fun _ _ ↦ (m.avg_mem _).1
      have := s.toAccuracy.tol
      simp only [bound,sub_self,zero_mul,add_zero]
      exact le_add_of_nonneg_right (by positivity)
    | of_succ r hr ih =>
      obtain ⟨j,hj⟩ := hq r hr
      have hle : (r:ℝ)+1 ≤ p := by exact_mod_cast hr
      have hcap : (p:ℝ) ≤ phaseLimit η := by exact_mod_cast s.size
      have hu := m.phase s hr (hR r hr) j hj (by push_cast;linarith : (2:ℝ) ≤ 2+(p-(↑(r+1:ℕ):ℝ)))
        (by unfold ceiling; push_cast;linarith [Nat.cast_nonneg (α := ℝ) r]) ih
      rw [m.settle,show 2+((p:ℝ)-↑(r+1:ℕ))+1 = 2+(p-r:ℝ) by push_cast;ring] at hu
      exact hu
  simpa using go 0 (Nat.zero_le _)

private theorem initial {w d : ℝ} (a : Accuracy η) (hw : 0 ≤ w)
    (h : (1-w)^2+d^2/64 - 10*tolerance η*w + 40*tolerance η ≤ 3*η^2) :
    1-100*η ≤ w-d := by
  have hη := pow_le_pow_left₀ a.pos.le a.small 2
  have ht := Accuracy.tol_le (η := η)
  have hu : w ≤ 4 := by
    by_contra! hl
    nlinarith only [h,hη,a.tol,hl,sq_nonneg d,sq_nonneg (w-4),
      mul_le_mul_of_nonneg_right (ht.trans hη) hw]
  have hh : (1-w)^2+d^2/64 ≤ 3*η^2 := by
    linarith only [h,mul_le_mul_of_nonneg_left hu a.tol.le]
  have hd : 1-w ≤ 2*η := by
    by_contra! hh'
    nlinarith only [hh,hh',a.pos,sq_nonneg d]
  have hd' : d ≤ 16*η := by
    by_contra! hh'
    nlinarith only [hh,hh',a.pos,sq_nonneg (1-w)]
  linarith [a.pos]

theorem performance (s : Schedule η n p)
    {R : Record (Fin n) b} {q : Fin l → ℝ}
    (h : m.ready R q η n (2+p) (m.bound η p 0)) :
    ∃ B, 1-100*η ≤ m.earn R q B n univ := by
  obtain ⟨U,D,hu,_,⟨B,hB⟩,he⟩ := h
  have hs : univ ∈ slice (Fin n) n := by simp
  refine ⟨B, le_trans (initial s.toAccuracy (hu _ hs).1 ?_) (hB _ hs trivial)⟩
  have hh : slice (Fin n) n = {univ} := by
    simpa [slice] using powersetCard_self (univ : Finset (Fin n))
  simp only [risk,cost,varOn,hh,expect_singleton,V_full,sub_self,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero] at he
  linarith only [he,m.entry s]

end Market

end Phase

end ProphetSeparation.Online
