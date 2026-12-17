module

public import ProphetSeparation.Model

/-!
# Conditional winning probabilities for finite supports

For any offline selection of exactly one identity, `choice_transfer` computes its expected
payoff from own-value marginals. `border` proves the necessary subset inequalities.
See Chen, Huang, Li and Tang, SODA 2025, §2.3.3 and Appendix B.
-/

@[expose] public noncomputable section

namespace ProphetSeparation

open Finset

variable {n : ℕ} (I : Instance n)

/-- Joint expectation of products factors by independence. -/
theorem joint_prod (f : Fin n → ℝ → ℝ) :
    joint I (fun x ↦ ∏ i, f i (x i)) = ∏ i, (I i).mean (f i) := by
  unfold Law.mean joint
  rw [prod_univ_sum]
  simp only [prod_mul_distrib]

/-- The product law has mass one. -/
theorem joint_one : joint I (fun _ ↦ 1) = 1 := by
  simpa [Law.mean, Law.total] using joint_prod I (fun _ _ ↦ 1)

/-- Monotonicity of expectation on the product support. -/
theorem joint_mono {f g : (Fin n → ℝ) → ℝ}
    (h : ∀ x, (∀ i, x i ∈ (I i).support) → f x ≤ g x) : joint I f ≤ joint I g := by
  unfold joint
  apply sum_le_sum
  intro x hx
  have hs := Fintype.mem_piFinset.mp hx
  exact mul_le_mul_of_nonneg_left (h x hs)
    (prod_nonneg fun i _ ↦ (I i).mass_nonneg _ (hs i))

/-- The product probability of an event on a single coordinate. -/
theorem joint_coord (i : Fin n) (f : ℝ → ℝ) :
    joint I (fun x ↦ f (x i)) = (I i).mean f := by
  have he := joint_prod I (fun j v ↦ if i = j then f v else 1)
  rw [prod_eq_single i] at he
  · simpa using he
  · intro j _ hji
    simp [Ne.symm hji, Law.mean, Law.total]
  · simp

/-- An offline rule selects one identity after seeing the complete profile. -/
abbrev Selector (n : ℕ) := (Fin n → ℝ) → Fin n

variable (w : Selector n)

/-- Conditional probability of selection at own value `v`, zero at null types. -/
def choiceProb (i : Fin n) (v : ℝ) : ℝ :=
  if v ∈ (I i).support then
    joint I (fun x ↦ if x i = v ∧ w x = i then 1 else 0) / (I i).mass v
  else 0

private theorem choiceMass_bounds (i : Fin n) {v : ℝ} (hv : v ∈ (I i).support) :
    joint I (fun x ↦ if x i = v ∧ w x = i then 1 else 0) ∈ Set.Icc 0 ((I i).mass v) := by
  constructor
  · have hz : joint I (fun _ ↦ 0) = 0 := by simp [joint]
    conv_lhs => rw [← hz]
    apply joint_mono
    intro x _
    split <;> simp
  · calc
      _ ≤ joint I (fun x ↦ if x i = v then 1 else 0) := by
        apply joint_mono
        intro x _
        by_cases he : x i = v <;> simp [he]
        split <;> simp
      _ = _ := by rw [joint_coord I i (fun u ↦ if u = v then 1 else 0)]
                  simp [Law.mean, mul_ite, hv]

/-- All conditional selection probabilities belong to the unit interval. -/
theorem choiceProb_mem (i : Fin n) (v : ℝ) : choiceProb I w i v ∈ Set.Icc 0 1 := by
  unfold choiceProb
  split
  · next hv =>
    obtain ⟨hl, hu⟩ := choiceMass_bounds I w i hv
    have hm := (I i).mass_nonneg v hv
    exact ⟨div_nonneg hl hm, div_le_one_of_le₀ hu hm⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem mass_mul_choiceProb (i : Fin n) {v : ℝ} (hv : v ∈ (I i).support) :
    (I i).mass v * choiceProb I w i v =
      joint I (fun x ↦ if x i = v ∧ w x = i then 1 else 0) := by
  rw [choiceProb, ite_eq_left hv]
  by_cases hz : (I i).mass v = 0
  · obtain ⟨hl, hu⟩ := choiceMass_bounds I w i hv
    rw [hz] at hu ⊢
    exact (zero_mul _).trans (le_antisymm hl hu)
  · exact mul_div_cancel₀ _ hz

private theorem choice_one_label (i : Fin n) (f : ℝ → ℝ) :
    (I i).mean (fun v ↦ choiceProb I w i v * f v) =
      joint I (fun x ↦ if w x = i then f (x i) else 0) := by
  unfold Law.mean
  simp_rw [← mul_assoc]
  have he : ∀ v ∈ (I i).support, (I i).mass v * choiceProb I w i v * f v =
      joint I (fun x ↦ if x i = v ∧ w x = i then 1 else 0) * f v :=
    fun v hv ↦ congrArg (· * f v) (mass_mul_choiceProb I w i hv)
  rw [sum_congr rfl he]
  unfold joint
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_eq_single_of_mem (x i) (Fintype.mem_piFinset.mp hx i)]
  · by_cases hw : w x = i <;> simp [hw]
  · intro v _ hne
    simp [Ne.symm hne]

/-- Transfer any local payoff to the selected coordinate of the joint draw. -/
theorem choice_transfer (S : Finset (Fin n)) (f : Fin n → ℝ → ℝ) :
    ∑ i ∈ S, (I i).mean (fun v ↦ choiceProb I w i v * f i v) =
      joint I (fun x ↦ if w x ∈ S then f (w x) (x (w x)) else 0) := by
  simp_rw [choice_one_label]
  unfold joint
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sum, sum_ite_eq]

/-- Total ex ante probability of being selected. -/
theorem choice_total : ∑ i, (I i).mean (choiceProb I w i) = 1 := by
  simpa [joint_one] using choice_transfer I w univ (fun _ _ ↦ 1)

/-- Every nonempty finite-support game admits a prophet selector, even with ties. -/
theorem exists_prophet_selector (hn : 0 < n) :
    ∃ w : Selector n, ∑ i, (I i).mean (fun v ↦ choiceProb I w i v * v) = prophet I := by
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  let w : Selector n := fun x ↦ (exists_mem_eq_sup' hu x).choose
  refine ⟨w, ?_⟩
  rw [choice_transfer I w univ (fun _ v ↦ v)]
  unfold prophet
  congr 1
  funext x
  simp only [mem_univ, ite_true, best, dite_eq_left hu]
  exact (exists_mem_eq_sup' hu x).choose_spec.2.symm


/-- Independence for a product restricted to a subset of identities. -/
theorem joint_prod_on (S : Finset (Fin n)) (f : Fin n → ℝ → ℝ) :
    joint I (fun x ↦ ∏ i ∈ S, f i (x i)) = ∏ i ∈ S, (I i).mean (f i) := by
  have he := joint_prod I (fun i v ↦ if i ∈ S then f i v else 1)
  have hmean (i : Fin n) : (I i).mean (fun v ↦ if i ∈ S then f i v else 1) =
      if i ∈ S then (I i).mean (f i) else 1 := by
    by_cases h : i ∈ S <;> simp [h, Law.mean, Law.total]
  simpa only [hmean, prod_ite_mem, univ_inter] using he

/-- Necessary single-item Border inequality. Eligibility may depend on the identity and
its own value. The same offline selector and probabilities work for every subset. -/
theorem border (S : Finset (Fin n)) (e : Fin n → ℝ → Prop) [∀ i v, Decidable (e i v)] :
    ∑ i ∈ S, (I i).mean (fun v ↦ if e i v then choiceProb I w i v else 0) ≤
      1 - ∏ i ∈ S, (1 - (I i).mean (fun v ↦ if e i v then 1 else 0)) := by
  let miss (i : Fin n) (v : ℝ) : ℝ := 1 - if e i v then 1 else 0
  have hm (i : Fin n) : (I i).mean (miss i) =
      1 - (I i).mean (fun v ↦ if e i v then 1 else 0) := by
    simp only [Law.mean, miss, mul_sub, mul_one, sum_sub_distrib, Law.total]
  have ht := choice_transfer I w S (fun i v ↦ if e i v then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at ht
  rw [ht]
  simp_rw [← hm]
  rw [← joint_prod_on I S miss]
  have hsub (f : (Fin n → ℝ) → ℝ) :
      1 - joint I f = joint I (fun x ↦ 1 - f x) := by
    have h := joint_one I
    unfold joint at h ⊢
    simp only [mul_sub, sum_sub_distrib, h]
  rw [hsub]
  apply joint_mono
  intro x _
  have hu : ∏ i ∈ S, miss i (x i) ≤ 1 := by
    apply prod_le_one₀
    · intro i _
      unfold miss
      split <;> simp
    · intro i _
      unfold miss
      split <;> simp
  split
  · next hw =>
    split
    · next he =>
      have hz : miss (w x) (x (w x)) = 0 := by simp [miss, he]
      rw [prod_eq_zero hw hz, sub_zero]
    · exact sub_nonneg.mpr hu
  · exact sub_nonneg.mpr hu

/-- A typewise online guarantee for every offline selector suffices for the prophet. -/
theorem prophet_of_choice (hn : 0 < n) {c : ℝ}
    (h : ∀ w : Selector n, c * ∑ i, (I i).mean (fun v ↦ choiceProb I w i v * v) ≤ online I) :
    c * prophet I ≤ online I := by
  obtain ⟨w, he⟩ := exists_prophet_selector I hn
  rw [← he]
  exact h w

end ProphetSeparation
