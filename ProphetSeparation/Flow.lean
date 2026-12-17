module

public import ProphetSeparation.Bellman
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Bellman comparison for independent arrivals

In remaining time `t`, the probability an identity has yet to arrive is `t`.
Write `a i` for the probability it has arrived without triggering acceptance.
The value of keeping the optimal continuation at every live state is `reserve`.
The algebraic inequality `flow_bound` compares its rate of change with the
payment rate under a proposed stopping rule.
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace Clock

open Finset

variable {n : ℕ} (I : Instance n)

/-- Continuation value from the remaining set. -/
def value (S : Finset (Fin n)) : ℝ := bellman I S.card S

/-- Value conditional on the next identity, before observing its realization. -/
def branch (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  (I i).mean fun v ↦ max v (value I (S.erase i))

/-- Uniform choice of the next identity. -/
theorem branch_sum (S : Finset (Fin n)) :
    ∑ i ∈ S, branch I S i = S.card * value I S := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs.card_pos.ne'
  have hp : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have he : value I S = (∑ i ∈ S, branch I S i) / S.card := by
    unfold value
    rw [hk, bellman]
    unfold nextMean
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [branch, value, card_erase_of_mem hi, hk, Nat.succ_sub_one]
    rw [hk]
  rw [he, mul_div_cancel₀ _ hp]

/-- Probability factor for identity `i` in the state with outstanding set `S`. -/
def factor (t : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then t else a i

/-- Joint mass on a family of identities, with exactly those in `S` outstanding. -/
def weight (t : ℝ) (a : Fin n → ℝ) (N S : Finset (Fin n)) : ℝ :=
  ∏ i ∈ N, factor t a S i

/-- Bellman value retained across live states. -/
def reserve (t : ℝ) (a : Fin n → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset, weight t a univ S * value I S

variable (t : ℝ) (a : Fin n → ℝ)

/-- Sum over live states gives the product of the individual survival probabilities. -/
theorem weight_sum (N : Finset (Fin n)) :
    ∑ S ∈ N.powerset, weight t a N S = ∏ i ∈ N, (t + a i) := by
  rw [prod_add (fun _ ↦ t) a N]
  refine sum_congr rfl fun S hS ↦ ?_
  unfold weight
  rw [← prod_sdiff (f := factor t a S) (mem_powerset.mp hS), mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi ↦ by simp [factor, hi]
  · exact prod_congr rfl fun i hi ↦ by simp [factor, (mem_sdiff.mp hi).2]

private theorem weight_insert (S : Finset (Fin n)) (i : Fin n) :
    weight t a (univ.erase i) (insert i S) = weight t a (univ.erase i) S := by
  refine prod_congr rfl fun j hj ↦ ?_
  simp [factor, (mem_erase.mp hj).1]

private theorem weight_erase_eq (S : Finset (Fin n)) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    weight t a (univ.erase i) S = weight t a (univ.erase j) S := by
  by_cases he : i = j
  · rw [he]
  have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm he, mem_univ _⟩
  have hi' : i ∈ univ.erase j := mem_erase.mpr ⟨he, mem_univ _⟩
  unfold weight
  rw [← mul_prod_erase _ _ hj', ← mul_prod_erase (univ.erase j) _ hi', erase_right_comm]
  simp [factor, hi, hj]

/-- At unit remaining time all labels are outstanding. -/
theorem reserve_one : reserve I 1 (fun _ ↦ 0) = online I := by
  unfold reserve
  rw [sum_eq_single_of_mem univ (mem_powerset.mpr (Subset.refl _))]
  · simp [weight, factor, value, online]
  intro S _ hne
  obtain ⟨i, hi⟩ := not_forall.mp (mt eq_univ_of_forall hne)
  have hz : factor 1 (fun _ ↦ 0) S i = 0 := by simp [factor, hi]
  rw [weight, prod_eq_zero (mem_univ i) hz, zero_mul]

/-- At exhaustion no continuation is possible. -/
theorem reserve_zero : reserve I 0 a = 0 := by
  refine sum_eq_zero fun S _ ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp [value, bellman]
  have hz : factor 0 a S i = 0 := by simp [factor, hi]
  rw [weight, prod_eq_zero (mem_univ i) hz, zero_mul]


variable (d : Fin n → ℝ)

/-- Product-rule expression for the derivative of the live-state reserve.
Here `d i` is the derivative of the rejected mass, hence minus the rejection rate. -/
def flow : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset,
    (∑ i, weight t a (univ.erase i) S * (if i ∈ S then 1 else d i)) * value I S

private theorem replace_branches (S : Finset (Fin n)) :
    (∑ i, weight t a (univ.erase i) S * (if i ∈ S then 1 else d i)) * value I S =
      ∑ i, weight t a (univ.erase i) S *
        (if i ∈ S then branch I S i else d i * value I S) := by
  rw [sum_mul, ← sub_eq_zero, ← sum_sub_distrib]
  have he (i : Fin n) :
      weight t a (univ.erase i) S * (if i ∈ S then 1 else d i) * value I S -
        weight t a (univ.erase i) S * (if i ∈ S then branch I S i else d i * value I S) =
      if i ∈ S then weight t a (univ.erase i) S * (value I S - branch I S i) else 0 := by
    split <;> ring
  simp only [he, sum_ite_mem, univ_inter]
  rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  calc
    _ = ∑ i ∈ S, weight t a (univ.erase j) S * (value I S - branch I S i) :=
      sum_congr rfl fun i hi ↦ by rw [weight_erase_eq t a S hi hj]
    _ = 0 := by rw [← mul_sum, sum_sub_distrib, branch_sum, sum_const, nsmul_eq_mul,
                    sub_self, mul_zero]

private theorem split_identity (i : Fin n) :
    ∑ S ∈ (univ : Finset (Fin n)).powerset, weight t a (univ.erase i) S *
        (if i ∈ S then branch I S i else d i * value I S) =
      ∑ S ∈ (univ.erase i).powerset, weight t a (univ.erase i) S *
        (branch I (insert i S) i + d i * value I S) := by
  have he : (univ : Finset (Fin n)).powerset = (insert i (univ.erase i)).powerset := by
    rw [insert_erase (mem_univ i)]
  rw [he, sum_powerset_insert (notMem_erase i univ), ← sum_add_distrib]
  refine sum_congr rfl fun S hS ↦ ?_
  have hi := notMem_mono (mem_powerset.mp hS) (notMem_erase i univ)
  rw [ite_eq_right hi, ite_eq_left (mem_insert_self i S), weight_insert, add_comm, mul_add]

/-- A local comparison after each possible reveal suffices to bound the total
instantaneous payment, with all other identities' survival factors included. -/
theorem flow_bound (g : Fin n → ℝ) (ht : 0 ≤ t) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i S, i ∉ S → g i ≤ branch I (insert i S) i + d i * value I S) :
    ∑ i, (∏ j ∈ univ.erase i, (t + a j)) * g i ≤ flow I t a d := by
  unfold flow
  simp_rw [replace_branches]
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  rw [split_identity, ← weight_sum, sum_mul]
  refine sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left
    (hb i S (notMem_mono (mem_powerset.mp hS) (notMem_erase i univ))) ?_
  apply prod_nonneg
  intro j _
  unfold factor
  split
  · exact ht
  · exact ha j

/-- Local comparison for a deterministic eligibility decision on the current observation. -/
theorem branch_bound (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S)
    (e : ℝ → Prop) [DecidablePred e] :
    (I i).mean (fun v ↦ if e v then v else 0) ≤ branch I (insert i S) i +
      ((I i).mean (fun v ↦ if e v then 1 else 0) - 1) * value I S := by
  unfold branch Law.mean
  rw [erase_insert hi]
  have he : (∑ v ∈ (I i).support, (I i).mass v * (if e v then (1 : ℝ) else 0)) - 1 =
      ∑ v ∈ (I i).support, (I i).mass v * ((if e v then 1 else 0) - 1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, Law.total]
  rw [he, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun v hv ↦ ?_
  rw [mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ ((I i).mass_nonneg _ hv)
  by_cases h : e v <;> simp [h, sub_eq_add_neg]

end Clock

end ProphetSeparation
