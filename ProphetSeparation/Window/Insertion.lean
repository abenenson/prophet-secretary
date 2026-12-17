module

public import ProphetSeparation.Window.Tail
public import ProphetSeparation.Date.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A late acceptance when one more label is available

Keep all ordinary decisions except those at the specified label. Accept
that label precisely in the final interval. This comparison uses the
original independent uniform dates and counts the loss of displaced
payments only in that interval.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (j : Fin n)
variable {U : Finset (Fin n)} {t : ℝ}

def defer : Rule n where
  accept i v := if i = j then (windows (fun _ _ ↦ duration)).accept i v else a.accept i v
  bounds i v u := by
    split
    · exact (windows (fun _ _ ↦ duration)).bounds i v u
    · exact a.bounds i v u
  measurable i v := by
    split
    · exact (windows (fun _ _ ↦ duration)).measurable i v
    · exact a.measurable i v
  right i v u := by
    split
    · exact (windows (fun _ _ ↦ duration)).right i v u
    · exact a.right i v u

theorem defer_survive (ht : 0 ≤ t) :
    survive I (defer a j) j t = 1 - max (duration - (1-t)) 0 := by
  have he : survive I (defer a j) j t = survive I (windows (fun _ _ ↦ duration)) j t := by
    simp only [survive, defer, ite_true]
  rw [he, windows_survive I _ (by norm_num [duration]) j ht, Clock.survival, mean_const]

theorem defer_gone (ht : 0 ≤ t) (hu : t ≤ deadline) :
    gone I (defer a j) j t = t := by
  have he := defer_survive I a j ht
  rw [survive_eq, max_eq_right (by unfold deadline at hu; linarith)] at he
  linarith

theorem defer_stock (hj : j ∉ U) (t : ℝ) :
    stock I (defer a j) U t = stock I a U t := by
  refine prod_congr rfl fun i hi ↦ ?_
  simp only [survive, defer, ite_eq_right (ne_of_mem_of_not_mem hi hj)]

theorem defer_density (hj : j ∉ U) (t : ℝ) :
    density I (defer a j) U t = density I a U t := by
  refine sum_congr rfl fun i hi ↦ ?_
  rw [defer_stock I a j (notMem_mono (erase_subset _ _) hj)]
  simp only [price, defer, ite_eq_right (ne_of_mem_of_not_mem hi hj)]

theorem density_insert (hj : j ∉ U) (t : ℝ) :
    density I a (insert j U) t =
      price I a j t * stock I a U t + survive I a j t * density I a U t := by
  rw [density, sum_insert hj, erase_insert hj, density, mul_sum]
  refine congrArg (price I a j t * stock I a U t + ·) (sum_congr rfl fun i hi ↦ ?_)
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hj).symm, stock,
    prod_insert (notMem_mono (erase_subset _ _) hj), stock, mul_left_comm]

theorem defer_before (hj : j ∉ U) (ht : 0 ≤ t) (hu : t < deadline) :
    density I (defer a j) (insert j U) t = density I a U t := by
  have h : price I (defer a j) j t = 0 := by
    unfold deadline at hu
    simp [price, defer, windows, hu, mean_const]
  rw [density_insert I _ j hj, h, zero_mul, zero_add, defer_density I a j hj,
    defer_survive I a j ht, max_eq_right (by unfold deadline at hu; linarith), sub_zero, one_mul]

theorem defer_after (hj : j ∉ U) (ht : deadline ≤ t) (hu : t ≤ 1)
    (hp : 0.1 ≤ stock I a univ 1) :
    0.1 * (I j).mean id + (1-duration) * density I a U t ≤
      density I (defer a j) (insert j U) t := by
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨deadline_mem.1.trans ht, hu⟩
  have h : price I (defer a j) j t = (I j).mean id := by
    unfold deadline at ht
    simp [price, defer, windows, not_lt.mpr ht]
    rfl
  rw [density_insert I _ j hj, h, defer_stock I a j hj, defer_density I a j hj,
    defer_survive I a j ht'.1, mul_comm ((I j).mean id)]
  refine add_le_add (mul_le_mul_of_nonneg_right (survival_lower I a hp U ht')
    (mean_nn _ fun v hv ↦ (I j).value_nonneg v hv)) ?_
  apply mul_le_mul_of_nonneg_right _ (density_nn I a U ht')
  exact sub_le_sub_left (max_le (sub_le_self _ (sub_nonneg.mpr hu))
    (by norm_num [duration])) _

theorem defer_payment (hj : j ∉ U) (ht : 0 ≤ t) (hu : t ≤ deadline)
    (hp : 0.1 ≤ stock I a univ 1) :
    tailPay I a U t + duration * (0.1 * (I j).mean id - tailPay I a U deadline) ≤
      tailPay I (defer a j) (insert j U) t := by
  have hd := deadline_mem.2.le
  have h₁ := reg_density I a U
  have h₂ := reg_density I (defer a j) (insert j U)
  have hb := intervalIntegral.integral_mono_on hd
    (intervalIntegrable_const.add ((h₁.int deadline 1).const_mul (1-duration))) (h₂.int _ _)
    (fun _ h ↦ defer_after I a j hj h.1 h.2 hp)
  rw [intervalIntegral.integral_add intervalIntegrable_const ((h₁.int _ _).const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    show 1 - deadline = duration by unfold deadline; ring] at hb
  unfold tailPay
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₁.int t deadline) (h₁.int _ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (h₂.int t deadline) (h₂.int _ 1),
      intervalIntegral.integral_congr_Ioo_of_le hu (g := density I a U)
        (fun _ h ↦ defer_before I a j hj (ht.trans h.1.le) h.2)]
  linarith

theorem defer_total (hj : j ∉ U) (f : Finset (Fin n) → ℝ) (t : ℝ) :
    total I (defer a j) U f t = total I a U f t := by
  refine sum_congr rfl fun S _ ↦ ?_
  rw [mass, mass, past, past]
  have he : (∏ i ∈ U \ S, gone I (defer a j) i t) = ∏ i ∈ U \ S, gone I a i t := by
    refine prod_congr rfl fun i hi ↦ ?_
    simp only [gone, pass, defer, ite_eq_right (ne_of_mem_of_not_mem (mem_sdiff.mp hi).1 hj)]
  rw [he]

/-- A direct lower bound for the continuation on histories with `j` present. -/
theorem insertion (hj : j ∉ U) (ht : 0 ≤ t) (hu : t ≤ deadline)
    (hp : 0.1 ≤ stock I a univ 1) :
    duration * (0.1 * (I j).mean id - tailPay I a U deadline) +
    (1-t) * tailPay I a U t ≤ (1-t) * total I a U (fun S ↦ Clock.value I (insert j S)) t := by
  have he : tailPay I (defer a j) U t = tailPay I a U t := by
    simp only [tailPay, defer_density I a j hj]
  have h := present_bound I (defer a j) hj ⟨ht, hu.trans deadline_mem.2.le⟩
  rw [defer_total I a j hj, defer_gone I a j ht hu, he] at h
  linarith only [h, defer_payment I a j hj ht hu hp]

end ProphetSeparation.Window
