module

public import ProphetSeparation.Date.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Live subsets under independent dates

`mass` gives the probability of no trigger and a specified outstanding
set. `aggregate_deriv` accounts for all transitions between live subsets.
Both the date rule and the optimal adaptive continuation will use this
identity with a different choice of continuation values.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (U : Finset (Fin n))

/-- Sum by the next identity instead of the set just before its arrival. -/
theorem sum_present (F : Finset (Fin n) → Fin n → ℝ) :
    ∑ S ∈ U.powerset, ∑ i ∈ S, F S i =
      ∑ i ∈ U, ∑ S ∈ (U.erase i).powerset, F (insert i S) i := by
  let G (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then F S i else 0
  have he (S) (hS : S ∈ U.powerset) : ∑ i ∈ S, F S i = ∑ i ∈ U, G S i := by
    simp only [G, sum_ite_mem,
      inter_eq_right.mpr (mem_powerset.mp hS)]
  rw [sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [show U.powerset = (insert i (U.erase i)).powerset by rw [insert_erase hi],
    sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_congr rfl fun S hS ↦ ?_
  have h := notMem_mono (mem_powerset.mp hS) (notMem_erase i U)
  simp [G, h]

/-- Sum by an identity among the labels already gone. -/
theorem sum_gone (F : Finset (Fin n) → Fin n → ℝ) :
    ∑ S ∈ U.powerset, ∑ i ∈ U \ S, F S i =
      ∑ i ∈ U, ∑ S ∈ (U.erase i).powerset, F S i := by
  let G (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then 0 else F S i
  have he (S) (_ : S ∈ U.powerset) : ∑ i ∈ U \ S, F S i = ∑ i ∈ U, G S i := by
    rw [show U \ S = U.filter (fun i ↦ i ∉ S) by ext; simp, sum_filter]
    simp only [G, ite_not]
  rw [sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [show U.powerset = (insert i (U.erase i)).powerset by rw [insert_erase hi],
    sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_congr rfl fun S hS ↦ ?_
  have h := notMem_mono (mem_powerset.mp hS) (notMem_erase i U)
  simp [G, h]

variable (I : Instance n) (a : Rule n)

/-- Joint probability that each of the given labels has arrived and passed. -/
def past (S : Finset (Fin n)) (t : ℝ) := ∏ i ∈ S, gone I a i t

/-- Joint probability that all labels in `U` have survived and exactly
`S ⊆ U` remain to arrive. -/
def mass (U S : Finset (Fin n)) (t : ℝ) := (1 - t)^S.card * past I a (U \ S) t

theorem mass_sum (t : ℝ) : ∑ S ∈ U.powerset, mass I a U S t = stock I a U t := by
  unfold stock
  simp only [survive_eq]
  rw [prod_add (fun _ ↦ 1 - t) (fun i ↦ gone I a i t) U]
  simp only [mass, past, prod_const]

theorem mass_nn (S : Finset (Fin n)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ mass I a U S t := by
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)
    (prod_nonneg fun i _ ↦ (gone_mem I a i ht.1).1)

theorem cont_past (S : Finset (Fin n)) : Continuous (past I a S) := by
  exact continuous_finsetProd _ fun i _ ↦ cont_gone I a i

theorem past_deriv (S : Finset (Fin n)) (t : ℝ) :
    HasDerivWithinAt (past I a S)
      (∑ i ∈ S, past I a (S.erase i) t * pass I a i t) (Ici t) t := by
  simpa only [smul_eq_mul, past, gone] using!
    HasDerivWithinAt.fun_finsetProd (u := S)
      (fun i _ ↦ (reg_pass I a i).deriv 0 t)

/-- Aggregate a continuation vector. Each component already includes a
factor `(1-t)^|S|` for outstanding dates. -/
def aggregate (I : Instance n) (a : Rule n) (U : Finset (Fin n))
    (W : Finset (Fin n) → ℝ → ℝ) (t : ℝ) :=
  ∑ S ∈ U.powerset, past I a (U \ S) t * W S t

theorem aggregate_zero (W : Finset (Fin n) → ℝ → ℝ) :
    aggregate I a U W 0 = W U 0 := by
  unfold aggregate
  rw [sum_eq_single_of_mem U (mem_powerset.mpr (Subset.refl _))]
  · simp [past]
  intro S hS hne
  obtain ⟨i, hi⟩ := sdiff_nonempty.mpr (mt (Subset.antisymm (mem_powerset.mp hS)) hne)
  rw [past, prod_eq_zero hi (gone_zero I a i), zero_mul]

theorem cont_aggregate {W : Finset (Fin n) → ℝ → ℝ} (hw : ∀ S, Continuous (W S)) :
    Continuous (aggregate I a U W) := by
  exact continuous_finsetSum _ fun S _ ↦ (cont_past I a _).mul (hw S)

private theorem pass_sum (W : Finset (Fin n) → ℝ → ℝ) (t : ℝ) :
    ∑ S ∈ U.powerset, (∑ i ∈ U \ S, past I a ((U \ S).erase i) t * pass I a i t) *
      W S t = ∑ S ∈ U.powerset, past I a (U \ S) t *
        ∑ i ∈ S, pass I a i t * W (S.erase i) t := by
  simp only [sum_mul, mul_sum]
  rw [sum_gone, sum_present]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun S hS ↦ ?_
  have h := notMem_mono (mem_powerset.mp hS) (notMem_erase i U)
  rw [erase_insert h, show U \ insert i S = (U \ S).erase i by ext; simp; tauto, mul_assoc]

/-- Differentiate through the subset distribution. A rejection transfers
weight from the previous state to the one with the arriving label removed. -/
theorem aggregate_deriv {W : Finset (Fin n) → ℝ → ℝ} {d : Finset (Fin n) → ℝ}
    {t : ℝ} (hd : ∀ S, HasDerivWithinAt (W S) (d S) (Ici t) t) :
    HasDerivWithinAt (aggregate I a U W)
      (∑ S ∈ U.powerset, past I a (U \ S) t *
        (d S + ∑ i ∈ S, pass I a i t * W (S.erase i) t)) (Ici t) t := by
  simp only [mul_add, sum_add_distrib]
  rw [← pass_sum, add_comm]
  simp only [← sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun S _ ↦ (past_deriv I a _ t).mul (hd S)

/-- Summing immediate payments in the subset representation gives the
product formula for the payment density. -/
theorem price_sum (t : ℝ) :
    ∑ S ∈ U.powerset, past I a (U \ S) t *
      (∑ i ∈ S, price I a i t * (1 - t)^(S.card - 1)) = density I a U t := by
  simp only [mul_sum]
  rw [sum_present]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mass_sum, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  have h := notMem_mono (mem_powerset.mp hS) (notMem_erase i U)
  rw [card_insert_of_notMem h, Nat.add_sub_cancel, mass,
    show U \ insert i S = U.erase i \ S by ext; simp; tauto]
  ring

end ProphetSeparation.Date
