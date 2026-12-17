module

public import ProphetSeparation.Date.Subsets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Date rules in order of revelation

`ordered` integrates over future arrival dates in increasing order. The
factor for a continuation on `k` labels includes the volume of all their
outstanding dates. `future_payment` identifies this expansion with the
independent survival products, also at intermediate times.

-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n)

/-- Integral over the as yet unrevealed dates. The first date has density
one per possible identity. Following a stop, the unused dates contribute
the volume of the remaining cube. -/
def ordered : ℕ → Finset (Fin n) → ℝ → ℝ
  | 0, _, _ => 0
  | k + 1, S, t => ∫ u in t..1, ∑ i ∈ S,
      (price I a i u * (1 - u)^k + pass I a i u * ordered k (S.erase i) u)

/-- Density of the first future arrival with its continuation. -/
def firstDensity (k : ℕ) (S : Finset (Fin n)) (t : ℝ) :=
  ∑ i ∈ S, (price I a i t * (1 - t)^k + pass I a i t * ordered I a k (S.erase i) t)

theorem reg_next (k : ℕ) (S : Finset (Fin n)) : Regular (firstDensity I a k S) := by
  have aux (j : ℕ) (T : Finset (Fin n))
      (h : ∀ V, Continuous (ordered I a j V)) : Regular (firstDensity I a j T) := by
    exact reg_sum fun i _ ↦ ((reg_price I a i).mul
      (regular_of_continuous (by fun_prop : Continuous (fun t : ℝ ↦ (1 - t)^j)))).add
      ((reg_pass I a i).mul (regular_of_continuous (h _)))
  induction k generalizing S with
  | zero => exact aux 0 S (fun _ ↦ by simp [ordered, continuous_const])
  | succ k ih =>
    apply aux
    intro T
    have e : ordered I a (k + 1) T = fun t ↦ -(∫ u in (1 : ℝ)..t, firstDensity I a k T u) := by
      funext t
      rw [ordered, intervalIntegral.integral_symm]
      rfl
    rw [e]
    exact ((ih T).primitive 1).neg

theorem cont_ordered (k : ℕ) (S : Finset (Fin n)) : Continuous (ordered I a k S) := by
  cases k with
  | zero => simp [ordered, continuous_const]
  | succ k =>
    have e : ordered I a (k + 1) S = fun t ↦ -(∫ u in (1 : ℝ)..t, firstDensity I a k S u) := by
      funext t
      rw [ordered, intervalIntegral.integral_symm]
      rfl
    rw [e]
    exact ((reg_next I a k S).primitive 1).neg

/-- The date rule's continuation from precisely `S`, weighted by the volume
of its possible dates. -/
def future (S : Finset (Fin n)) := ordered I a S.card S

theorem future_one (S : Finset (Fin n)) : future I a S 1 = 0 := by
  unfold future
  cases S.card <;> simp [ordered]

theorem future_deriv (S : Finset (Fin n)) (t : ℝ) :
    HasDerivWithinAt (future I a S)
      (-(∑ i ∈ S, (price I a i t * (1 - t)^(S.card - 1) +
        pass I a i t * future I a (S.erase i) t))) (Ici t) t := by
  have h (i : Fin n) (hi : i ∈ S) :
      future I a (S.erase i) = ordered I a (S.card - 1) (S.erase i) := by
    rw [future, card_erase_of_mem hi]
  have e : (∑ i ∈ S, (price I a i t * (1 - t)^(S.card - 1) +
      pass I a i t * future I a (S.erase i) t)) = firstDensity I a (S.card - 1) S t :=
    sum_congr rfl fun i hi ↦ by rw [h i hi]
  rw [e, future]
  cases hc : S.card with
  | zero =>
    have he := card_eq_zero.mp hc
    subst S
    simpa [ordered, firstDensity] using hasDerivWithinAt_const t (Ici t) (0 : ℝ)
  | succ k =>
    have he : ordered I a (k + 1) S = fun s ↦ -(∫ u in (1 : ℝ)..s, firstDensity I a k S u) := by
      funext s
      rw [ordered, intervalIntegral.integral_symm]
      rfl
    rw [he, Nat.succ_sub_one]
    exact ((reg_next I a k S).deriv 1 t).neg

theorem future_sum_deriv (U : Finset (Fin n)) (t : ℝ) :
    HasDerivWithinAt (aggregate I a U (future I a)) (-density I a U t) (Ici t) t := by
  have h := aggregate_deriv U I a (fun S ↦ future_deriv I a S t)
  rw [← price_sum, ← sum_neg_distrib]
  convert h using 1
  refine sum_congr rfl fun S _ ↦ ?_
  rw [sum_add_distrib]
  ring

/-- The unnormalized future payment on a surviving family equals the
integral of its payment density from the current date to expiry. -/
theorem future_payment (U : Finset (Fin n)) {t : ℝ} (ht : t ≤ 1) :
    aggregate I a U (future I a) t = ∫ u in t..1, density I a U u := by
  have h := integrate (g := fun u ↦ -(1 : ℝ) * density I a U u) ht
    (cont_aggregate U I a (W := future I a)
      (fun S ↦ cont_ordered I a S.card S)).continuousOn
    (fun u _ ↦ by rw [neg_one_mul]; exact future_sum_deriv I a U u)
    ((reg_const _).mul (reg_density I a U))
  have he : aggregate I a U (future I a) 1 = 0 := by simp [aggregate, future_one]
  rw [he, intervalIntegral.integral_const_mul] at h
  linarith only [h]

/-- The same payment can be computed by integrating in order of revelation. -/
theorem payment_ordered : payment I a = ordered I a n univ 0 := by
  rw [payment_eq, ← future_payment _ _ _ zero_le_one, aggregate_zero, future, card_univ,
    Fintype.card_fin]

end ProphetSeparation.Date
