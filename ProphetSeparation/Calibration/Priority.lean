module

public import ProphetSeparation.Winner
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Fixed priority for the prophet

Break every tie by the larger label, including ties at zero. Conditional on
a supported positive-mass atom, the probability of selection then factors
into the probabilities that the other labels miss the preceding atoms.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration

open Finset

variable {n : ℕ}

/-- Lexicographic order of offers, from worst to best. -/
def key (i : Fin n) (v : ℝ) : ℝ ×ₗ Fin n := toLex (v, i)

/-- Select the greatest value, breaking ties by the largest identity. -/
def priority (hn : 0 < n) : Selector n := fun x ↦
  (univ.exists_max_image (fun i ↦ key i (x i)) ⟨⟨0, hn⟩, mem_univ _⟩).choose

theorem le_priority (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    key i (x i) ≤ key (priority hn x) (x (priority hn x)) :=
  (univ.exists_max_image (fun j ↦ key j (x j)) ⟨⟨0, hn⟩, mem_univ _⟩).choose_spec.2 i
    (mem_univ i)

/-- The selected atom is characterized by all rivals missing the preceding set. -/
theorem priority_iff (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    priority hn x = i ↔ ∀ j ≠ i, key j (x j) ≤ key i (x i) := by
  constructor
  · rintro rfl j _
    exact le_priority hn x j
  · intro h
    by_contra hne
    have he := le_antisymm (h _ hne) (le_priority hn x i)
    exact hne (congrArg (fun z : ℝ ×ₗ Fin n ↦ (ofLex z).2) he)

/-- The fixed priority rule, including all zero ties, pays exactly the prophet. -/
theorem priority_pay (I : Instance n) (hn : 0 < n) :
    ∑ i, (I i).mean (fun v ↦ choiceProb I (priority hn) i v * v) = prophet I := by
  rw [choice_transfer I (priority hn) univ (fun _ v ↦ v)]
  unfold prophet
  apply congrArg (joint I)
  funext x
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  simp only [mem_univ, ite_true, best, dite_eq_left hu]
  refine le_antisymm (le_sup' x (mem_univ _)) ((sup'_le_iff hu x).mpr ?_)
  intro j _
  rcases Prod.Lex.toLex_le_toLex.mp (le_priority hn x j) with h | h
  · exact h.le
  · exact h.1.le

/-- Probability of missing all atoms strictly ahead of a specified offer. -/
def miss (I : Instance n) (i : Fin n) (v : ℝ) (j : Fin n) : ℝ :=
  (I j).mean (fun u ↦ if key j u ≤ key i v then 1 else 0)

/-- The conditional score of a non-null atom factors over its rivals. -/
theorem priority_score (I : Instance n) (hn : 0 < n) (i : Fin n) {v : ℝ}
    (hv : v ∈ (I i).support) (hpos : 0 < (I i).mass v) :
    choiceProb I (priority hn) i v = ∏ j ∈ univ.erase i, miss I i v j := by
  let f (j : Fin n) (u : ℝ) :=
    if j = i then (if u = v then (1 : ℝ) else 0) else if key j u ≤ key i v then 1 else 0
  have he (x : Fin n → ℝ) :
      (if x i = v ∧ priority hn x = i then (1 : ℝ) else 0) = ∏ j, f j (x j) := by
    by_cases hx : x i = v ∧ priority hn x = i
    · rw [ite_eq_left hx]
      symm
      refine prod_eq_one fun j _ ↦ ?_
      by_cases hj : j = i
      · simp [f, hj, hx.1]
      · have hj' := (priority_iff hn x i).mp hx.2 j hj
        rw [hx.1] at hj'
        simp [f, hj, hj']
    rw [ite_eq_right hx]
    symm
    by_cases hi : x i = v
    · have h := mt (priority_iff hn x i).mpr (fun h ↦ hx ⟨hi, h⟩)
      push Not at h
      obtain ⟨j, hj, hj'⟩ := h
      rw [hi] at hj'
      exact prod_eq_zero (mem_univ j) (by simp [f, hj, hj'.not_ge])
    · exact prod_eq_zero (mem_univ i) (by simp [f, hi])
  rw [choiceProb, ite_eq_left hv, funext he, joint_prod, ← prod_erase_mul _ _ (mem_univ i)]
  have hi : (I i).mean (f i) = (I i).mass v := by simp [Law.mean, f, mul_ite, hv]
  rw [hi, mul_div_cancel_right₀ _ hpos.ne']
  exact prod_congr rfl fun j hj ↦ by simp [miss, f, (mem_erase.mp hj).1]

end ProphetSeparation.Calibration
