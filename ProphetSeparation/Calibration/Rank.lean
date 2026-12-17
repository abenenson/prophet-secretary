module

public import ProphetSeparation.Calibration.Atoms
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A shared antiderivative pays for all atomic ranks

Induct on the largest remaining key. The rank intervals are disjoint
even across different labels. A single increasing primitive bounds
their total charge and allows atoms with zero score.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Finset

variable {n : ℕ} {I : Instance n} {K : ℝ → ℝ}

private theorem key_inj :
    Function.Injective (fun a : Σ _ : Fin n, ℝ ↦ key a.1 a.2) := by
  rintro ⟨i, v⟩ ⟨j, u⟩ h
  have he : (v, i) = (u, j) := congrArg ofLex h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rfl

private theorem rank_sum_le (hn : 0 < n) (hK : MonotoneOn K (Icc 0 1))
    (S : Finset (Σ _ : Fin n, ℝ)) (hS : ∀ a ∈ S, a.2 ∈ atoms (I a.1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hu : ∀ a ∈ S, enter I a.1 a.2 ≤ x) :
    ∑ a ∈ S, (K (enter I a.1 a.2) - K (leave I a.1 a.2)) ≤ K x - K 0 := by
  induction S using Finset.induction_on_max_value (fun a : Σ _ : Fin n, ℝ ↦ key a.1 a.2) generalizing x with
  | empty =>
    rw [sum_empty]
    exact sub_nonneg.mpr (hK (left_mem_Icc.mpr zero_le_one) hx hx.1)
  | insert a S ha h ih =>
    have h₀ := hS a (mem_insert_self _ _)
    obtain ⟨hl, hm, hr⟩ := rank_bounds hn h₀
    have ht := hK ⟨hl.trans hm, hr⟩ hx (hu a (mem_insert_self _ _))
    have hi := ih (fun b hb ↦ hS b (mem_insert_of_mem hb)) ⟨hl, hm.trans hr⟩ (by
      intro b hb
      apply rank_order
      exact lt_of_le_of_ne (h b hb) (fun he ↦ ha (key_inj he ▸ hb)))
    rw [sum_insert ha]
    linarith only [hi, ht]

theorem rank_sum (I : Instance n) (hn : 0 < n) (hK : MonotoneOn K (Icc 0 1)) :
    ∑ i, ∑ v ∈ atoms (I i), (K (enter I i v) - K (leave I i v)) ≤ K 1 - K 0 := by
  rw [sum_sigma']
  exact rank_sum_le hn hK _ (fun _ h ↦ (mem_sigma.mp h).2) (right_mem_Icc.mpr zero_le_one)
    (fun _ h ↦ (rank_bounds hn (mem_sigma.mp h).2).2.2)

end ProphetSeparation.Calibration
