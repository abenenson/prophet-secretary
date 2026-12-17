module

public import ProphetSeparation.Sharp.Benchmark
public import ProphetSeparation.Sharp.Sound
public import ProphetSeparation.Waiting.Flow
public import ProphetSeparation.Window.Insertion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for the individual labels

Rejecting zero never hurts the rule. This gives a uniform stock bound
for every ordinary label. It also bounds the named stock below by 0.871.
No symmetry of the ordinary tests is imposed.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Sharp

open Finset Upper Date MeasureTheory
open Window (stock_le_one stock_erase mean_mul mean_sub)
open Wait (trigger flow)
open Set (Icc Ici)

variable {n : ℕ} {I : Instance n} {a : Rule n}

/-- Every date rule can reject zeros and retain at least its old payment. -/
theorem skip_zero (I : Instance n) (a : Rule n) :
    ∃ b : Rule n, (∀ i t, b.accept i 0 t = 0) ∧ payment I a ≤ payment I b := by
  let x : Scale n := fun _ v ↦ if v = 0 then ⊥ else ⊤
  refine ⟨thin a x, by simp [thin, x], sum_le_sum fun i _ ↦ mean_mono _ fun v hv ↦ ?_⟩
  by_cases h : v = 0
  · simp [h]
  rw [select_thin, show (x i v : ℝ) = 1 by simp [x,h], one_mul]
  exact mul_le_mul_of_nonneg_left (chance_ge I a x i v) ((I i).value_nonneg v hv)

theorem trigger_deriv (I : Instance n) (a : Rule n) (i : Fin n) (t : ℝ) :
    HasDerivWithinAt (survive I a i) (-trigger I a i t) (Ici t) t := by
  have e : survive I a i = fun u ↦ 1 - ∫ s in (0:ℝ)..u, trigger I a i s := by
    ext u
    rw [survive, ← mean_integral (I i) (a.accept i) (fun v _ ↦ a.reg i v)]
    rfl
  rw [e]
  have h : Regular (trigger I a i) := reg_mean _ fun v _ ↦ a.reg i v
  exact (h.deriv 0 t).const_sub 1

private theorem survive_lower (ha : ∀ i t, a.accept i 0 t = 0) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (i : Fin n) :
    (I i).mean (fun v ↦ if v = 0 then 1 else 0) ≤ survive I a i t := by
  rw [survive, le_sub_comm, ← mean_const (I i) 1, ← mean_sub]
  refine mean_mono _ fun v _ ↦ ?_
  by_cases hv : v = 0
  · simp [hv, ha, mean_const]
  have he := intervalIntegral.integral_mono_on ht.1 ((a.reg i v).int _ _)
    (intervalIntegrable_const (c := (1:ℝ))) (fun u _ ↦ (a.bounds i v u).2)
  simpa [hv, mean_const] using he.trans (by simpa using ht.2 : (∫ _ in (0:ℝ)..t, (1:ℝ)) ≤ 1)

theorem named_survive (ha : ∀ i t, a.accept i 0 t = 0) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) {i : Fin n} (hi : I i = named) :
    survive I a i t ∈ Icc (0.8:ℝ) 1 := by
  refine ⟨le_trans ?_ (survive_lower ha ht i), (survive_mem I a i ht.1).2⟩
  rw [hi]
  have e : named.mean (fun v ↦ if v = 0 then 1 else 0) =
      1 - named.mean (fun v ↦ if 0 < v then 1 else 0) := by
    rw [← mean_const named 1, ← mean_sub]
    apply Window.mean_congr
    intro v hv
    rcases (named.value_nonneg v hv).eq_or_lt with h | h
    · simp [← h, mean_const]
    · simp [h, h.ne', mean_const]
  rw [e, named_mass]
  norm_num

private theorem ordinary_survive (ha : ∀ i t, a.accept i 0 t = 0) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) {i : Fin n} (hi : I i = ordinary) :
    99999999/100000000 ≤ survive I a i t := by
  refine le_trans ?_ (survive_lower ha ht i)
  rw [hi]
  exact le_trans (by norm_num) (ordinary_lower _ (fun v ↦ by split <;> norm_num) (by simp))

theorem linear_pay (I : Instance n) (a : Rule n) (i : Fin n) (w y t : ℝ) :
    w * price I a i t - y * trigger I a i t =
      (I i).mean (fun v ↦ (w*v-y) * a.accept i v t) := by
  rw [price, trigger, ← mean_mul, ← mean_mul, ← mean_sub]
  exact congrArg (I i).mean (funext fun v ↦ by ring)

theorem mark_price {i : Fin n} (hi : I i = named) (t w y : ℝ) (hy : 0 ≤ y) :
    w * price I a i t - y * trigger I a i t ≤
      weigh (fun v ↦ max (w*v-y) 0) marks := by
  rw [linear_pay, hi, ← mean_named _ (by simp [hy])]
  refine mean_mono _ fun v _ ↦ ?_
  rcases le_total (w*v) y with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (a.bounds i v t).1).trans
      (le_max_right _ _)
  · exact (mul_le_of_le_one_right (sub_nonneg.mpr h) (a.bounds i v t).2).trans (le_max_left _ _)

private theorem one_price {i : Fin n} (hi : I i = ordinary) (t w y : ℝ)
    (hw : 0 ≤ w) (hy : 0 ≤ y) :
    w * price I a i t - y * trigger I a i t ≤ gain D.p D.vs w y / N := by
  rw [linear_pay, hi, ← add_le_add_iff_left y]
  conv_lhs => lhs; rw [← mean_const ordinary y]
  rw [← Window.mean_add]
  refine le_trans (b := step ordinary w y) (mean_mono _ fun v _ ↦ ?_) (D.step_bound hn hk hw hy)
  rcases le_total (w*v) y with h | h
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (a.bounds i v t).1)).trans (le_max_right _ _)
  · linarith only [mul_le_of_le_one_right (sub_nonneg.mpr h) (a.bounds i v t).2,
      le_max_left (w*v) y]

/-- Individual price gains add after a single leave-one-out correction. -/
theorem aggregate (ha : ∀ i t, a.accept i 0 t = 0) (U : Finset (Fin n)) (hc : U.card = N)
    (hl : ∀ i ∈ U, I i = ordinary) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (w y : ℝ) (hw : 0 ≤ w) (hy : 0 ≤ y) :
    w * density I a U t - y * flow I a U t ≤
      stock I a U t * (100000000/99999999 * gain D.p D.vs w y) := by
  let g := gain D.p D.vs w y
  have hg : 0 ≤ g/N := div_nonneg (D.gain_nonneg _ hw) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _i ∈ U, g/N * (100000000/99999999 * stock I a U t) := by
      rw [density, flow, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun i hi ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ← sub_mul]
      refine mul_le_mul (one_price (hl i hi) _ w y hw hy) ?_ (stock_nn _ _ _ ht) hg
      rw [← stock_erase I a U hi]
      linarith only [mul_le_mul_of_nonneg_right (ordinary_survive ha ht (hl i hi))
        (stock_nn I a (U.erase i) ht)]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, hc]
      unfold g N
      push_cast
      ring

end ProphetSeparation.Sharp
