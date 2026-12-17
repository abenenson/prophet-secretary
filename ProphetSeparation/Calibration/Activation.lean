module

public import ProphetSeparation.Calibration.Adjacent
public import ProphetSeparation.Calibration.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A prior bound from the ordered atoms of one label

Each atom at least as valuable as the current one remains active
through the current crossing, including any ties of score.
The survival difference therefore pays for the whole prior mass.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Clock Finset

variable {n : ℕ} {I : Instance n} {hn : 0 < n}
    (s : Schedule I (priority hn) (720 / 1000)) (i : Fin n) {u v : ℝ}

/-- Mass coordinate where the activation of an atom ends. -/
def exitAt (v : ℝ) : ℝ := s.coord (s.x i v)

theorem exit_nonneg (v : ℝ) : 0 ≤ exitAt s i v :=
  div_nonneg (s.clock_nonneg (s.duration i v).1) (by norm_num)

theorem exit_time (v : ℝ) : timeAt s (exitAt s i v) = s.x i v :=
  timeAt_coord s (s.duration i v).1

theorem exit_own (v : ℝ) : own s i (exitAt s i v) = choiceProb I (priority hn) i v := by
  rw [own, exit_time, s.exactArea, mul_div_cancel_left₀ _ (by norm_num)]

theorem exit_le (v : ℝ) : exitAt s i v ≤ 1 :=
  (coord_le_own s i (exit_nonneg s i v)).trans ((exit_own s i v).trans_le
    (choiceProb_mem I (priority hn) i v).2)

theorem exit_mono (hu : u ∈ atoms (I i)) (hv : v ∈ atoms (I i)) (h : u ≤ v) :
    exitAt s i u ≤ exitAt s i v := by
  apply ((own_strict s i).le_iff_le (exit_nonneg s i u) (exit_nonneg s i v)).mp
  rw [exit_own, exit_own]
  exact priority_mono hn hu hv h

theorem alive_diff (x y : ℝ) :
    alive s i y - alive s i x =
    ∑ u ∈ atoms (I i), (I i).mass u *
      (max (s.x i u - timeAt s x) 0 - max (s.x i u - timeAt s y) 0) := by
  simp only [alive, survival, atom_mean, mul_sub, sum_sub_distrib]
  ring

theorem active_prior (hv : v ∈ atoms (I i)) :
    Prior s i (ahead (I i) v + (I i).mass v) (exitAt s i v) := by
  refine ⟨add_nonneg (ahead_nonneg _ _) (atom_pos hv).le, exit_nonneg s i v, ?_⟩
  intro x y hx hxy hy
  have ht := (timeAt_strict s).monotoneOn hx (hx.trans hxy) hxy
  rw [ahead_add hv, sum_mul, alive_diff]
  let f := fun u ↦ (I i).mass u *
    (max (s.x i u - timeAt s x) 0 - max (s.x i u - timeAt s y) 0)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) (filter_subset (v ≤ ·) _) ?_)
  · apply sum_le_sum
    intro u hu
    obtain ⟨hu, hvu⟩ := mem_filter.mp hu
    have he := (timeAt_strict s).monotoneOn (hx.trans hxy) (exit_nonneg s i u)
      (hy.trans (exit_mono s i hv hu hvu))
    rw [exit_time] at he
    unfold f
    rw [max_eq_left (sub_nonneg.mpr (ht.trans he)), max_eq_left (sub_nonneg.mpr he)]
    exact le_of_eq (by ring)
  · intro u hu _
    exact mul_nonneg (atom_pos hu).le
      (sub_nonneg.mpr (max_le_max (sub_le_sub_left ht _) le_rfl))

theorem ahead_prior (hv : v ∈ atoms (I i)) :
    Prior s i (ahead (I i) v) (exitAt s i v) :=
  (active_prior s i hv).reduce (ahead_nonneg _ _) (le_add_of_nonneg_right (atom_pos hv).le)

end ProphetSeparation.Calibration
