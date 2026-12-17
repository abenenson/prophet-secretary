module

public import ProphetSeparation.Online.Phase.Accuracy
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


/-- Numbers of labels still to come at the successive phase entrances. -/
def left (n r : ℕ) := n / 2^r

variable {n p : ℕ} {η : ℝ}
@[simp] theorem left_zero (n) : left n 0 = n := by simp [left]
theorem left_add (n r s) : left n (r+s) = left n r / 2^s := by
  rw [left,left,pow_add,Nat.div_div_eq_div_mul]
theorem half (n r) : left n (r+1) = left n r / 2 := by rw [left_add,pow_one]
theorem left_le (n r) : left n r ≤ n := Nat.div_le_self ..

structure Schedule (η : ℝ) (n p : ℕ) : Prop extends Accuracy η where
  size : p ≤ phaseLimit η
  active : ∀ r < p, 2 ≤ left n r
  long : ∀ r < p, n ≤ left n r * 2^phaseLimit η

namespace Schedule
variable (s : Schedule η n p)
include s
theorem positive {r} (h : r < p) : 0 < left n (r+1) := by
  rw [half]; have := s.active r h;omega
theorem short {r} (h : r < p) : left n r ≤ 3*left n (r+1) := by
  rw [half]; have := s.active r h;omega
end Schedule

namespace Market

variable (m : Market n) {T : ℝ}

/-- A single geometric budget. The changes in the clipped price telescope
and the halved weights pay for the carried part of the gain. -/
theorem geometric (s : Schedule η n p) (hT : 1 ≤ T) (j : ℕ) :
    ∑ r ∈ range p, (left n r:ℝ)/n * m.total (m.floorAt (left n (r+1)) T j)
      ≤ 18*T*2^j := by
  let A := T*2^j
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ (by norm_num))
  let w (r) := (left n r:ℝ)/n
  let z (r) := min 1 (m.floorAt (left n r) T j)
  have hw (r : ℕ) : 0 ≤ w r := by unfold w;positivity
  have hz (r : ℕ) : 0 ≤ z r := le_min zero_le_one (m.price_mem _).1
  have hq (r : ℕ) (hr : r < p) :
      w (r+1)*m.tailSum (m.floorAt (left n (r+1)) T j) ≤ A :=
    (mul_le_mul_of_nonneg_left (m.price_tail (quota_ge (s.positive hr) (left_le ..) hT j))
      (hw (r+1))).trans_eq (quota_scale (s.positive hr) (left_le ..) T j)
  let u (r) := if r = 0 then 1 else z r
  let v (r) := 2*w r*m.total (u r)+4*A*u r
  have hi (r : ℕ) (hr : r ∈ range p) :
      w r * m.total (m.floorAt (left n (r+1)) T j) ≤ 3*(v r - v (r+1)) := by
    have h := mem_range.mp hr
    have h1 : 2*w (r+1) ≤ w r := by
      unfold w
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast
        (show 2*left n (r+1) ≤ left n r by rw [half];omega)) (by positivity)
    have h2 : w r ≤ 3*w (r+1) := by
      unfold w
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast s.short h) (by positivity)
    have hx : m.floorAt (left n (r+1)) T j ≤ m.floorAt (left n r) T j :=
      m.price_anti (div_le_div_of_nonneg_left (by have hT' := zero_le_one.trans hT; positivity)
        (by exact_mod_cast s.positive h) (by exact_mod_cast (show left n (r+1) ≤ left n r by
          rw [half];omega)))
    have h3 : z (r+1) ≤ u r := by
      unfold u
      split
      · exact min_le_left ..
      · exact min_le_min le_rfl hx
    have h4 : w (r+1)*(m.total (z (r+1)) - m.total (u r)) ≤ (u r-z (r+1))*A := by
      rcases le_total 1 (m.floorAt (left n (r+1)) T j) with he|he
      · have hu : u r ≤ 1 := by unfold u;split;exact le_rfl;exact min_le_left ..
        have hh : z (r+1) = 1 := min_eq_left he
        rw [le_antisymm hu (hh ▸ h3 : 1 ≤ u r),hh]
        simp
      refine (mul_le_mul_of_nonneg_left (m.total_diff h3) (hw _)).trans ?_
      rw [mul_left_comm,show z (r+1) = _ from min_eq_right he]
      exact mul_le_mul_of_nonneg_left (hq r h) (sub_nonneg.mpr (by rwa [← min_eq_right he]))
    have h5 := mul_le_mul_of_nonneg_left
      (m.total_anti (show z (r+1) ≤ m.floorAt (left n (r+1)) T j from min_le_right ..)) (hw r)
    have h6 : 0 ≤ u r := by unfold u;split;norm_num;apply hz
    unfold v
    rw [show u (r+1) = z (r+1) by simp [u]]
    linarith only [h4,h5,mul_le_mul_of_nonneg_right h1 (m.total_nn h6),
      mul_le_mul_of_nonneg_right h2 (m.total_nn (hz (r+1))), mul_nonneg (hw r) (m.total_nn h6),
      mul_nonneg (sub_nonneg.mpr h3) (zero_le_one.trans ha)]
  have he := sum_le_sum hi
  rw [← mul_sum,sum_range_sub'] at he
  have hu : 0 ≤ u p := by unfold u;split;norm_num;apply hz
  have hv : 0 ≤ v p := by
    have := hw p
    have := m.total_nn hu
    unfold v
    have hAp : 0 ≤ A := zero_le_one.trans ha
    positivity
  have h0 : v 0 ≤ 2+4*A := by
    have hw0 : w 0 ≤ 1 := by
      simp only [w,left_zero];exact div_self_le_one _
    simp only [v,u,ite_true,mul_one]
    linarith only [mul_le_mul_of_nonneg_left m.total_one (hw 0),hw0]
  change (∑ r ∈ range p, w r * _) ≤ _
  unfold A at h0 ha
  linarith only [he,hv,h0,ha]

end Market

end Phase

end ProphetSeparation.Online
