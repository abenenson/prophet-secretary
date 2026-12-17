module

public import ProphetSeparation.Barrier.Result
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith

/-!
# The first-eligible constant

`c_first` takes a supremum over full-information families of tables.
`position_guarantee` and `le_c_first` are its two operational bounds.
`c_first_lt` applies the common finite witness to all mixtures at once.
-/

@[expose] public noncomputable section

namespace ProphetSeparation
open MeasureTheory Finset
variable {n : ℕ}

/-- Expected payment under an independent choice of the entire table on a
finite-support instance. Integrability makes the seed average an expectation. -/
def FirstPayoff (I : Instance n) (r : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (e : Ω → FirstEligible n),
    Integrable (fun ω ↦ reward I (first (e ω))) μ ∧
      r = ∫ ω, reward I (first (e ω)) ∂μ

/-- The laws are known, so the distribution of first-eligible tables may be
chosen separately for each finite-support instance. -/
structure FirstStrategy where
  pay : ∀ {n : ℕ}, Instance n → ℝ
  valid : ∀ {n : ℕ} (I : Instance n), FirstPayoff I (pay I)

/-- Ratios on nonempty finite-support instances with positive benchmark. -/
def FirstStrategy.ratios (s : FirstStrategy) : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : 0 < n) (I : Instance n), 0 < prophet I ∧ r = s.pay I / prophet I}

/-- Worst-case ratios attained by instance-dependent families. -/
def firstGuarantees : Set ℝ := Set.range fun s : FirstStrategy ↦ sInf s.ratios

/-- Best worst-case guarantee of first-eligible rules on finite supports,
including integrable independent seed mixtures chosen per instance. -/
def c_first : ℝ := sSup firstGuarantees

variable (I : Instance n)

/-- A pure table is an independent mixture with a constant seed. -/
theorem firstPayoff_pure (e : FirstEligible n) : FirstPayoff I (reward I (first e)) := by
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ ↦ e,
    integrable_const _, ?_⟩
  simp

/-- Randomization on a probability space of any universe cannot beat all pure tables. -/
theorem pure_dominates {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (e : Ω → FirstEligible n)
    (hint : Integrable (fun ω ↦ reward I (first (e ω))) μ) :
    ∃ f : FirstEligible n, (∫ ω, reward I (first (e ω)) ∂μ) ≤ reward I (first f) := by
  obtain ⟨ω, hω⟩ := exists_integral_le hint
  exact ⟨e ω, hω⟩

theorem FirstPayoff.pure {I : Instance n} {r : ℝ} (h : FirstPayoff I r) :
    ∃ e : FirstEligible n, r ≤ reward I (first e) := by
  obtain ⟨Ω, m, μ, hp, e, hi, rfl⟩ := h
  exact pure_dominates I μ e hi

theorem reward_nonneg (π : Policy n) : 0 ≤ reward I π := by
  suffices ∀ k S h, 0 ≤ play I π k S h from this n _ _
  intro k
  induction k with
  | zero => simp [play]
  | succ k ih =>
    intro S l
    rw [play, nextMean]
    refine div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun v hv ↦
      mul_nonneg ((I i).mass_nonneg v hv) ?_) (Nat.cast_nonneg _)
    dsimp only
    split
    · exact (I i).value_nonneg v hv
    · exact ih _ _

theorem FirstPayoff.nonneg {I : Instance n} {r : ℝ} (h : FirstPayoff I r) : 0 ≤ r := by
  obtain ⟨Ω, m, μ, hp, e, hi, rfl⟩ := h
  exact integral_nonneg fun _ ↦ reward_nonneg I _

theorem FirstStrategy.ratios_nonempty (s : FirstStrategy) : s.ratios.Nonempty := by
  obtain ⟨_, m, hm, J, hp, _⟩ := finiteRatios_nonempty
  exact ⟨_, m, hm, J, hp, rfl⟩

theorem FirstStrategy.ratios_bddBelow (s : FirstStrategy) : BddBelow s.ratios := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, J, hp, rfl⟩
  exact div_nonneg (s.valid J).nonneg hp.le

theorem firstGuarantees_nonempty : firstGuarantees.Nonempty := by
  let s : FirstStrategy :=
    ⟨fun J ↦ reward J (first fun _ _ _ ↦ false), fun J ↦ firstPayoff_pure J _⟩
  exact ⟨_, s, rfl⟩

open Barrier.Example

theorem firstGuarantees_bound {r : ℝ} (hr : r ∈ firstGuarantees) :
    r ≤ 1439538050 / 1992992225 := by
  obtain ⟨s, rfl⟩ := hr
  have hp : 0 < prophet instance8 := lt_of_lt_of_le (by norm_num) benchmark
  refine le_trans (csInf_le s.ratios_bddBelow ⟨_, by decide, instance8, hp, rfl⟩)
    ((div_le_iff₀ hp).mpr ?_)
  obtain ⟨Ω, m, μ, hpμ, e, _, he⟩ := s.valid instance8
  rw [he]
  exact (mixture μ e).trans (le_trans (by norm_num)
    (mul_le_mul_of_nonneg_left benchmark (by norm_num)))

theorem firstGuarantees_bddAbove : BddAbove firstGuarantees := by
  exact ⟨_, fun _ hr ↦ firstGuarantees_bound hr⟩

/-- The common payment bound leaves slack even after taking the supremum. -/
theorem c_first_bound : c_first ≤ 1439538050 / 1992992225 := by
  exact csSup_le firstGuarantees_nonempty fun _ hr ↦ firstGuarantees_bound hr

/-- The best worst-case first-eligible guarantee on finite supports is below 0.7223. -/
theorem c_first_lt : c_first < 7223 / 10000 := by
  exact c_first_bound.trans_lt (by norm_num)

/-- Every value below `c_first` is earned by a single first-eligible table on each
nonempty finite-support instance. -/
theorem position_guarantee (hn : 0 < n) {b : ℝ} (hb : b < c_first) :
    ∃ e : FirstEligible n, b * prophet I ≤ reward I (first e) := by
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_lt_of_lt_csSup firstGuarantees_nonempty hb
  obtain ⟨e, he⟩ := (s.valid I).pure
  refine ⟨e, le_trans ?_ he⟩
  have hp : 0 ≤ prophet I := by
    refine sum_nonneg fun x hx ↦ ?_
    have h := Fintype.mem_piFinset.mp hx
    refine mul_nonneg (prod_nonneg fun i _ ↦ (I i).mass_nonneg _ (h i)) ?_
    let i : Fin n := ⟨0, hn⟩
    rw [best, dite_eq_left ⟨i, mem_univ _⟩]
    exact ((I i).value_nonneg _ (h i)).trans (le_sup' _ (mem_univ _))
  rcases hp.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact (s.valid I).nonneg
  exact (le_div_iff₀ h).mp (hs.le.trans
    (csInf_le s.ratios_bddBelow ⟨n, hn, I, h, rfl⟩))

/-- Uniform pure-table guarantees lower bound the supremum over seed mixtures. -/
theorem le_c_first {b : ℝ}
    (h : ∀ {m : ℕ}, 0 < m → ∀ J : Instance m,
      ∃ e : FirstEligible m, b * prophet J ≤ reward J (first e)) :
    b ≤ c_first := by
  classical
  let e {k : ℕ} (J : Instance k) : FirstEligible k :=
    if hk : 0 < k then (h hk J).choose else fun _ _ _ ↦ false
  let s : FirstStrategy := ⟨fun J ↦ reward J (first (e J)), fun J ↦ firstPayoff_pure J _⟩
  refine le_csSup_of_le firstGuarantees_bddAbove ⟨s, rfl⟩ (le_csInf s.ratios_nonempty ?_)
  rintro r ⟨k, hk, J, hp, rfl⟩
  apply (le_div_iff₀ hp).mpr
  simpa only [s, e, dite_eq_left hk] using (h hk J).choose_spec

/-- Only the first `n` positions and on-support offers matter, so a maximizing
single table exists on every finite-support instance. -/
theorem exists_best_table :
    ∃ e : FirstEligible n, ∀ f : FirstEligible n, reward I (first f) ≤ reward I (first e) := by
  classical
  let T := Fin n → (i : Fin n) → ↥(I i).support → Bool
  let extend (a : T) : FirstEligible n := fun k i v ↦
    if hk : k < n then if hv : v ∈ (I i).support then a ⟨k, hk⟩ i ⟨v, hv⟩ else false
    else false
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun a ↦ reward I (first (extend a)))
    ⟨fun _ _ _ ↦ false, mem_univ _⟩
  refine ⟨extend a, fun f ↦ ?_⟩
  let b : T := fun k i v ↦ f k i v
  refine le_trans (le_of_eq ?_) (ha b (mem_univ _))
  suffices ∀ k S h, h.length + k = n →
      play I (first f) k S h = play I (first (extend b)) k S h from
    this n univ [] (by simp)
  intro k
  induction k with
  | zero => simp [play]
  | succ k ih =>
    intro S h hk
    rw [play, play, nextMean, nextMean]
    refine congrArg (· / (S.card : ℝ)) (sum_congr rfl fun i _ ↦
      sum_congr rfl fun v hv ↦ ?_)
    have hl : h.length < n := by omega
    have hd : first (extend b) h i v = first f h i v := by
      simp only [first, extend, b, dite_eq_left hl, dite_eq_left hv]
    dsimp only
    rw [hd, ih _ _ (by simp only [List.length_cons]; omega)]

/-- The endpoint itself is guaranteed by a pure table on each nonempty
finite-support instance. -/
theorem position_endpoint (hn : 0 < n) :
    ∃ e : FirstEligible n, c_first * prophet I ≤ reward I (first e) := by
  obtain ⟨e, he⟩ := exists_best_table I
  refine ⟨e, ?_⟩
  by_cases hp : 0 < prophet I
  · refine (le_div_iff₀ hp).mp (le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_)
    obtain ⟨f, hf⟩ := position_guarantee I hn hb
    exact (le_div_iff₀ hp).mpr (hf.trans (he f))
  · obtain ⟨f, hf⟩ := position_guarantee I hn (sub_one_lt c_first)
    exact (mul_le_mul_of_nonpos_right (sub_one_lt c_first).le (le_of_not_gt hp)).trans
      (hf.trans (he f))

/-- The best worst-case guarantee over instance-dependent integrable mixtures
is the infimum of the maximum pure-table ratio on each nonempty finite-support
instance with positive benchmark. -/
theorem c_first_eq_sInf :
    c_first = sInf {r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (J : Instance n), 0 < prophet J ∧
      IsGreatest (Set.range fun e : FirstEligible n ↦ reward J (first e) / prophet J) r} := by
  choose e he using fun (k : ℕ) (J : Instance k) ↦ exists_best_table J
  let s : FirstStrategy :=
    ⟨fun {k} J ↦ reward J (first (e k J)), fun J ↦ firstPayoff_pure J _⟩
  trans sInf s.ratios
  · refine le_antisymm (le_csInf s.ratios_nonempty ?_)
      (le_csSup firstGuarantees_bddAbove ⟨s, rfl⟩)
    rintro _ ⟨k, hk, J, hp, rfl⟩
    obtain ⟨f, hf⟩ := position_endpoint J hk
    exact (le_div_iff₀ hp).mpr (hf.trans (he k J f))
  apply congrArg sInf
  symm
  ext r
  constructor
  · rintro ⟨k, hk, J, hp, ⟨f, rfl⟩, hf⟩
    exact ⟨k, hk, J, hp, le_antisymm (div_le_div_of_nonneg_right (he k J f) hp.le)
      (hf ⟨e k J, rfl⟩)⟩
  · rintro ⟨k, hk, J, hp, rfl⟩
    refine ⟨k, hk, J, hp, ⟨e k J, rfl⟩, ?_⟩
    rintro _ ⟨f, rfl⟩
    exact div_le_div_of_nonneg_right (he k J f) hp.le

end ProphetSeparation
