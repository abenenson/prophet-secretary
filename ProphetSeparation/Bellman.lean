module

public import ProphetSeparation.Model

/-!
# Optimal stopping for finite-support instances

`optimal_reward` and `reward_le_online` characterize the Bellman value using policies
that only see the observed prefix. The worst-case ratio is a genuine real infimum.
-/

public noncomputable section

namespace ProphetSeparation

open Finset

variable {n : ℕ} (I : Instance n)

/-- Monotonicity of the one-step expectation on the possible observations. -/
theorem nextMean_mono {S : Finset (Fin n)} {f g : Fin n → ℝ → ℝ}
    (h : ∀ i ∈ S, ∀ v ∈ (I i).support, f i v ≤ g i v) :
    nextMean I S f ≤ nextMean I S g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i hi ↦ sum_le_sum fun v hv ↦
    mul_le_mul_of_nonneg_left (h i hi v hv) ((I i).mass_nonneg v hv)) (Nat.cast_nonneg _)

/-- Every finite-support policy is dominated at every history, including off-path histories. -/
theorem play_le_bellman (π : Policy n) (k : ℕ) (S : Finset (Fin n)) (h : History n) :
    play I π k S h ≤ bellman I k S := by
  induction k generalizing S h with
  | zero => simp [play, bellman]
  | succ k ih =>
    rw [play, bellman]
    apply nextMean_mono
    intro i _ v _
    split
    · exact le_max_left _ _
    · exact (ih _ _).trans (le_max_right _ _)

/-- The finite-support Bellman optimum dominates every online policy. -/
theorem reward_le_online (π : Policy n) : reward I π ≤ online I := by
  exact play_le_bellman I π n univ []

/-- The observable history determines the correct Bellman state. -/
theorem optimal_play (k : ℕ) (h : History n) (hk : (remaining h).card = k) :
    play I (optimal I) k (remaining h) h = bellman I k (remaining h) := by
  induction k generalizing h with
  | zero => simp [play, bellman]
  | succ k ih =>
    rw [play, bellman]
    unfold nextMean Law.mean
    congr 1
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun v _ ↦ ?_
    have hc : ((remaining h).erase i).card = k := by rw [card_erase_of_mem hi, hk]; rfl
    have he := ih ((i, v) :: h) hc
    rw [remaining] at he
    simp only [he, optimal, hc, decide_eq_true_eq]
    split
    · next hle => rw [max_eq_left hle]
    · next hlt => rw [max_eq_right (le_of_not_ge hlt)]

/-- A deterministic policy attains the full-information finite-support optimum. -/
theorem optimal_reward : reward I (optimal I) = online I := by
  exact optimal_play I n [] (by simp [remaining])

/-- The finite-support dynamic program has nonnegative value. -/
theorem bellman_nonneg (k : ℕ) (S : Finset (Fin n)) : 0 ≤ bellman I k S := by
  cases k with
  | zero => simp [bellman]
  | succ k =>
    rw [bellman]
    exact div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun v hv ↦
      mul_nonneg ((I i).mass_nonneg v hv) ((I i).value_nonneg v hv |>.trans
        (le_max_left _ _))) (Nat.cast_nonneg _)

/-- The finite-support online optimum is nonnegative. -/
theorem online_nonneg : 0 ≤ online I := by
  exact bellman_nonneg I n univ

/-- The finite-support ratio set is bounded below by zero. -/
theorem finiteRatios_bddBelow : BddBelow finiteRatios := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, J, hp, rfl⟩
  exact div_nonneg (online_nonneg J) hp.le

/-- A single sure unit offer has a positive benchmark. -/
theorem finiteRatios_nonempty : finiteRatios.Nonempty := by
  let L : Law := ⟨{1}, fun _ ↦ 1, by simp, by simp, by simp⟩
  let J : Instance 1 := fun _ ↦ L
  refine ⟨_, 1, Nat.one_pos, J, ?_, rfl⟩
  simp [prophet, joint, best, J, L, Fintype.piFinset_singleton]

/-- Every positive-benchmark finite-support instance bounds the infimum from above. -/
theorem c_finite_le (hn : 0 < n) (hp : 0 < prophet I) : c_finite ≤ online I / prophet I := by
  exact csInf_le finiteRatios_bddBelow ⟨n, hn, I, hp, rfl⟩

/-- Transfer a uniform finite-support performance guarantee to the worst-case constant. -/
theorem le_c_finite {c : ℝ}
    (h : ∀ {m : ℕ}, 0 < m → ∀ J : Instance m, c * prophet J ≤ online J) :
    c ≤ c_finite := by
  apply le_csInf finiteRatios_nonempty
  rintro _ ⟨_, hn, J, hp, rfl⟩
  exact (le_div_iff₀ hp).mpr (h hn J)

end ProphetSeparation
