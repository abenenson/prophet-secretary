module

public import ProphetSeparation.Window.Subgames
public import ProphetSeparation.Date.Subsets
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unnormalized subset expectations

The subset distribution assigns a factor of remaining time to each
outstanding label. Its derivative only needs the costs of removing
one label at a time.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date Clock
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (U : Finset (Fin n))
variable (f : Finset (Fin n) → ℝ)

/-- Unconditional mass of `f` on the event that no label in `U` has stopped. -/
def total (t : ℝ) : ℝ := ∑ S ∈ U.powerset, mass I a U S t * f S

theorem total_const (c t : ℝ) :
    total I a U (fun _ ↦ c) t = stock I a U t * c := by
  rw [total, ← sum_mul, mass_sum]

theorem total_mono {g : Finset (Fin n) → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ S ⊆ U, f S ≤ g S) : total I a U f t ≤ total I a U g t := by
  exact sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS))
    (mass_nn U I a S ht)

theorem total_nn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : ∀ S ⊆ U, 0 ≤ f S) :
    0 ≤ total I a U f t := by
  exact sum_nonneg fun S hS ↦ mul_nonneg (mass_nn U I a S ht) (h S (mem_powerset.mp hS))

def scaled (S : Finset (Fin n)) (t : ℝ) := (1 - t)^S.card * f S

theorem total_eq : total I a U f = aggregate I a U (scaled f) := by
  funext t
  exact sum_congr rfl fun _ _ ↦ by unfold mass scaled; ring

theorem cont_total : Continuous (total I a U f) := by
  rw [total_eq]
  exact cont_aggregate U I a (fun S ↦ by unfold scaled; fun_prop)

theorem total_zero : total I a U f 0 = f U := by
  rw [total_eq, aggregate_zero]
  simp [scaled]

theorem scaled_deriv (S : Finset (Fin n)) (t : ℝ) :
    HasDerivWithinAt (scaled f S)
      (-(S.card * f S * (1 - t)^(S.card - 1))) (Ici t) t := by
  have h := ((((hasDerivAt_id' t).const_sub (1 : ℝ)).pow S.card).mul_const (f S)).hasDerivWithinAt
    (s := Ici t)
  unfold scaled
  convert h using 1
  ring

/-- Reindex over the subsets just after the current arrival. -/
theorem expose (g : Fin n → Finset (Fin n) → ℝ) (t : ℝ) :
    ∑ S ∈ U.powerset, past I a (U \ S) t *
        (∑ i ∈ S, g i (S.erase i) * (1 - t)^(S.card - 1)) =
      ∑ i ∈ U, total I a (U.erase i) (g i) t := by
  simp only [mul_sum]
  rw [sum_present]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun S hS ↦ ?_
  have h := notMem_mono (mem_powerset.mp hS) (notMem_erase i U)
  rw [card_insert_of_notMem h, Nat.add_sub_cancel, mass, erase_insert h,
    show U \ insert i S = U.erase i \ S by ext; simp; tauto]
  ring

theorem total_deriv (t : ℝ) :
    HasDerivWithinAt (total I a U f)
      (∑ i ∈ U, total I a (U.erase i)
        (fun S ↦ pass I a i t * f S - f (insert i S)) t) (Ici t) t := by
  rw [total_eq, ← expose]
  convert aggregate_deriv U I a (fun S ↦ scaled_deriv f S t) using 1
  refine sum_congr rfl fun S _ ↦ congrArg (past I a (U \ S) t * ·) ?_
  have he (i) (hi : i ∈ S) :
      (pass I a i t * f (S.erase i) - f (insert i (S.erase i))) * (1-t)^(S.card-1) =
      pass I a i t * scaled f (S.erase i) t - f S * (1-t)^(S.card-1) := by
    rw [insert_erase hi, scaled, card_erase_of_mem hi]
    ring
  rw [sum_congr rfl he, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

/-- The Bellman identity can be averaged over an arbitrary live family. -/
theorem balance (t : ℝ) :
    ∑ i ∈ U, total I a (U.erase i) (fun S ↦ value I (insert i S)) t =
    ∑ i ∈ U, total I a (U.erase i) (fun S ↦ (I i).mean
      (fun v ↦ max v (value I S))) t := by
  rw [← expose, ← expose]
  refine sum_congr rfl fun S _ ↦ congrArg (past I a (U \ S) t * ·) ?_
  rw [← sum_mul, ← sum_mul]
  refine congrArg (· * (1-t)^(S.card-1)) ?_
  change _ = ∑ i ∈ S, branch I S i
  rw [branch_sum, sum_congr rfl (fun i hi ↦ congrArg (value I) (insert_erase hi)),
    sum_const, nsmul_eq_mul]

end ProphetSeparation.Window
