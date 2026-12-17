module

public import ProphetSeparation.Calibration.Result
public import ProphetSeparation.Dyadic
public import ProphetSeparation.Upper.Ceiling

/-!
# Full-information bounds for general laws
-/

@[expose] public noncomputable section

namespace ProphetSeparation
variable {n : ℕ} {ε : ℝ}

/-- Any bound on the Bellman optimum gives an admissible policy witness. -/
theorem General.approx (I : General.Instance n) {c : ℝ} (hε : 0 < ε)
    (h : c * General.prophet I ≤ General.online I) :
    ∃ π : Policy n, General.Admissible π ∧
      c * General.prophet I - ε ≤ General.reward I π := by
  refine ⟨General.optimal I, General.optimal_admissible I, ?_⟩
  rw [General.optimal_reward]
  exact (sub_le_self _ hε.le).trans h

/-- On a finite instance the Bellman optimum dominates the calibrated first-eligible table. -/
theorem calibrated (I : Instance n) : (720 / 1000) * prophet I ≤ online I := by
  obtain ⟨e, he⟩ := calibrated_first I
  exact he.trans (reward_le_online I (first e))

/-- The finite-support infimum inherits the calibrated guarantee. -/
theorem calibrated_le_c_finite : 720 / 1000 ≤ c_finite :=
  le_c_finite fun _ I ↦ calibrated I

/-- The Bellman guarantee extends to independent nonnegative laws with finite
expected maximum, including unbounded and atomic laws. -/
theorem calibrated_general (hn : 0 < n) (I : General.Instance n) :
    (720 / 1000) * General.prophet I ≤ General.online I :=
  transfer (fun _ J ↦ calibrated J) hn I

/-- An admissible policy achieves the calibrated guarantee up to any positive error. -/
theorem calibrated_approx (hn : 0 < n) (I : General.Instance n) (hε : 0 < ε) :
    ∃ π : Policy n, General.Admissible π ∧
      (720 / 1000) * General.prophet I - ε ≤ General.reward I π :=
  General.approx I hε (calibrated_general hn I)

/-- The finite-support ceiling is also strict for the general-law constant. -/
theorem c_adaptive_lt : c_adaptive < 722635386 / 10^9 := by
  exact c_adaptive_le_c_finite.trans_lt finite_ceiling

end ProphetSeparation
