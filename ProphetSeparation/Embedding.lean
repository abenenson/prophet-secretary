module

public import ProphetSeparation.General
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Atomic measures and compatibility of both games
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace General
open Finset MeasureTheory Filter

variable {n : ℕ} {μ : Measure ℝ} {L : Law}

/-- The measure concentrates on the listed values and assigns the listed masses. -/
structure Represents (μ : Measure ℝ) (L : Law) : Prop where
  almost : ∀ᵐ v ∂μ, v ∈ L.support
  mass : ∀ v ∈ L.support, μ.real {v} = L.mass v

theorem integral_finite {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    {ν : Measure X} [IsFiniteMeasure ν] {S : Finset X}
    (h : ∀ᵐ x ∂ν, x ∈ S) (f : X → ℝ) :
    ∫ x, f x ∂ν = ∑ x ∈ S, ν.real {x} * f x := by
  have he := setIntegral_finset (μ := ν) (f := f) S IntegrableOn.finset
  rw [Measure.restrict_eq_self_of_ae_mem (s := (S : Set X)) h] at he
  simpa only [smul_eq_mul] using he

theorem Represents.integral [IsFiniteMeasure μ] (h : Represents μ L) (f : ℝ → ℝ) :
    ∫ x, f x ∂μ = L.mean f := by
  rw [integral_finite h.almost, Law.mean]
  exact sum_congr rfl fun v hv ↦ by rw [h.mass v hv]

variable {I : ProphetSeparation.Instance n} {m : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (m i)]

theorem ae_support (h : ∀ i, Represents (m i) (I i)) :
    ∀ᵐ x ∂Measure.pi m, x ∈ Fintype.piFinset (fun i ↦ (I i).support) := by
  simp only [Fintype.mem_piFinset, ae_all_iff]
  exact fun i ↦ (measurePreserving_eval m i).quasiMeasurePreserving.ae (h i).almost

theorem joint_eq (h : ∀ i, Represents (m i) (I i)) (f : (Fin n → ℝ) → ℝ) :
    ∫ x, f x ∂Measure.pi m = joint I f := by
  rw [integral_finite (ae_support h), joint]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact congrArg (· * f x) (prod_congr rfl fun i _ ↦
    (h i).mass (x i) (Fintype.mem_piFinset.mp hx i))

/-- Atomic probability measure on the public support. -/
def atomic (L : Law) : Measure ℝ :=
  ∑ v ∈ L.support, ENNReal.ofReal (L.mass v) • Measure.dirac v

instance atomic_prob (L : Law) : IsProbabilityMeasure (atomic L) := by
  constructor
  rw [atomic, sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one, ← ENNReal.ofReal_sum_of_nonneg L.mass_nonneg, L.total, ENNReal.ofReal_one]

theorem atomic_represents (L : Law) : Represents (atomic L) L := by
  constructor
  · rw [ae_iff, atomic, sum_apply]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp [Measure.dirac_apply, hv]
  · intro v hv
    rw [measureReal_def, atomic, sum_apply, Finset.sum_eq_single_of_mem v hv]
    · simp [ENNReal.toReal_ofReal (L.mass_nonneg v hv)]
    · intro w _ hw
      simp [hw]

theorem finite_law [IsProbabilityMeasure μ] (S : Finset ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ S) (hp : ∀ v ∈ S, 0 ≤ v) : ∃ L, Represents μ L := by
  have he := integral_finite hs fun _ ↦ 1
  have ht : ∑ v ∈ S, μ.real {v} = 1 := by simpa using he.symm
  exact ⟨⟨S, fun v ↦ μ.real {v}, hp, fun _ _ ↦ measureReal_nonneg, ht⟩, hs, fun _ _ ↦ rfl⟩

theorem integrable_joint (h : ∀ i, Represents (m i) (I i)) (f : (Fin n → ℝ) → ℝ) :
    Integrable f (Measure.pi m) := by
  let U := Fintype.piFinset (fun i ↦ (I i).support)
  have he := Measure.restrict_eq_self_of_ae_mem (μ := Measure.pi m)
    (s := (U : Set (Fin n → ℝ))) (ae_support h)
  have hi : IntegrableOn f (U : Set (Fin n → ℝ)) (Measure.pi m) := IntegrableOn.finset
  rwa [IntegrableOn, he] at hi

variable (I)

/-- Embed the finite-support game into the general one, with the same labels. -/
def embed : Instance n where
  law i := atomic (I i)
  prob i := atomic_prob (I i)
  nonneg i := (atomic_represents (I i)).almost.mono fun v hv ↦ (I i).value_nonneg v hv
  finite := integrable_joint (I := I) (m := fun i ↦ atomic (I i))
    (fun i ↦ atomic_represents (I i)) best

theorem prophet_embed : prophet (embed I) = ProphetSeparation.prophet I := by
  exact joint_eq (m := fun i ↦ atomic (I i)) (I := I) (fun i ↦ atomic_represents _) best

theorem bellman_embed (k : ℕ) (S : Finset (Fin n)) :
    bellman (embed I) k S = ProphetSeparation.bellman I k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [bellman, nextMean, ProphetSeparation.bellman, ProphetSeparation.nextMean]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [ih]
    exact (atomic_represents (I i)).integral _

theorem online_embed : online (embed I) = ProphetSeparation.online I := by
  exact bellman_embed I n univ

end General


/-- Ratios for full-information stopping with known independent nonnegative laws,
finite expected maximum and uniform order without replacement. The only exclusion
is the zero benchmark. No boundedness or density condition is imposed. -/
def ratios : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : 0 < n) (I : General.Instance n),
    0 < General.prophet I ∧ General.online I / General.prophet I = r}

/-- Worst-case ratio for independent nonnegative laws with finite expected maximum
and uniform order without replacement, without boundedness or density assumptions. -/
def c_adaptive : ℝ := sInf ratios

theorem finiteRatios_subset : finiteRatios ⊆ ratios := by
  rintro _ ⟨n, hn, I, hp, rfl⟩
  refine ⟨n, hn, General.embed I, ?_, ?_⟩
  · rwa [General.prophet_embed]
  rw [General.prophet_embed, General.online_embed]

theorem ratios_nonempty : ratios.Nonempty := by
  exact finiteRatios_nonempty.mono finiteRatios_subset

theorem ratios_bddBelow : BddBelow ratios := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, I, hp, rfl⟩
  exact div_nonneg (General.online_nonneg I) hp.le

theorem c_adaptive_le_c_finite : c_adaptive ≤ c_finite := by
  exact csInf_le_csInf ratios_bddBelow finiteRatios_nonempty finiteRatios_subset

theorem c_adaptive_le {n : ℕ} (hn : 0 < n) (I : General.Instance n) (hp : 0 < General.prophet I) :
    c_adaptive ≤ General.online I / General.prophet I := by
  exact csInf_le ratios_bddBelow ⟨n, hn, I, hp, rfl⟩

theorem le_c_adaptive {c : ℝ} (h : ∀ {n : ℕ}, 0 < n → ∀ I : General.Instance n,
    c * General.prophet I ≤ General.online I) : c ≤ c_adaptive := by
  apply le_csInf ratios_nonempty
  rintro _ ⟨_, hn, I, hp, rfl⟩
  exact (le_div_iff₀ hp).mpr (h hn I)

end ProphetSeparation
