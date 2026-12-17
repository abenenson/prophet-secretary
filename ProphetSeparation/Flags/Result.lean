module

public import ProphetSeparation.Flags.Transfer
public import ProphetSeparation.Flags.Sharp
public import ProphetSeparation.First
import Mathlib.Tactic.Positivity

/-!
# Guarantees with designated flags

The deterministic flag table may be chosen separately for every instance.
The bounds hold for general laws, including unbounded offers with integrable
maximum. The harmonic example concerns only the intermediate proxy step.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Flags
open Finset MeasureTheory

variable {n : ℕ} (I : General.Instance n)

/-- Resampling one coordinate independently preserves the product law. -/
private theorem resample (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ ↦ Function.update p.1 i p.2)
      ((Measure.pi I.law).prod (I.law i)) (Measure.pi I.law) := by
  let R (p : (Fin n → ℝ) × ℝ) := Function.update p.1 i p.2
  have hm : Measurable R := measurable_update'
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have he : R ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i Set.univ) ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage, R, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_,by simpa using h i⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using h j
    · rintro ⟨h,h'⟩ j
      by_cases hj : j = i
      · simpa [hj] using h'
      · simpa [hj] using h j
  rw [Measure.map_apply hm (.univ_pi hs),he,Measure.prod_prod,Measure.pi_pi,
    ← prod_erase_mul _ _ (mem_univ i), Function.update_self, measure_univ, mul_one,
    ← prod_erase_mul _ (fun j ↦ I.law j (s j)) (mem_univ i)]
  exact congrArg (· * I.law i (s i)) (prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (mem_erase.mp hj).1])

private def peak (S : Finset (Fin n)) (x : Fin n → ℝ) :=
  best (fun i ↦ if i ∈ S then x i else 0)

private theorem peak_int (S : Finset (Fin n)) : Integrable (peak S) (Measure.pi I.law) := by
  have hm : Measurable (peak S) := by
    unfold peak
    suffices Measurable (fun x : Fin n → ℝ ↦ fun i ↦ if i ∈ S then x i else 0) from
      General.best_continuous.measurable.comp this
    refine .of_eval fun i ↦ ?_
    by_cases hi : i ∈ S
    · simpa [hi] using (measurable_pi_apply i (X := fun _ : Fin n ↦ ℝ))
    · simp [hi,measurable_const]
  refine I.finite.mono' hm.aestronglyMeasurable ?_
  filter_upwards [General.ae_nonneg I] with x hx
  have h : 0 ≤ peak S x := General.best_nonneg (fun i ↦ by split <;> simp [hx i])
  rw [Real.norm_of_nonneg h]
  exact General.best_mono fun i ↦ by dsimp only; split <;> simp [hx i]

private theorem peak_step {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) {z : ℝ}
    (hz : z ≤ ∫ x, peak (S.erase i) x ∂Measure.pi I.law) :
    (∫ v, max v z ∂I.law i) ≤ ∫ x, peak S x ∂Measure.pi I.law := by
  let R (p : (Fin n → ℝ) × ℝ) := Function.update p.1 i p.2
  have h := resample I i
  have hi' := peak_int I S
  have hg : Integrable (peak S ∘ R) ((Measure.pi I.law).prod (I.law i)) :=
    (h.integrable_comp hi'.aestronglyMeasurable).mpr hi'
  have he : (∫ p, (peak S ∘ R) p ∂(Measure.pi I.law).prod (I.law i)) =
      ∫ x, peak S x ∂Measure.pi I.law := by
    have hm := integral_map h.measurable.aemeasurable
      (f := peak S) (by rw [h.map_eq]; exact hi'.aestronglyMeasurable)
    rw [h.map_eq] at hm
    exact hm.symm
  rw [← he,integral_prod_symm _ hg]
  refine integral_mono_ae (General.integrable_step I i z) hg.integral_prod_right ?_
  filter_upwards [hg.prod_left_ae,I.nonneg i] with v hv hv'
  refine max_le ?_ (hz.trans (integral_mono (peak_int I _) hv ?_))
  · have hle (x : Fin n → ℝ) : v ≤ (peak S ∘ R) (x,v) := by
      have := General.le_best (fun j ↦ if j ∈ S then R (x,v) j else 0) i
      simpa [peak,R,hi] using this
    simpa using integral_mono (integrable_const v) hv hle
  · intro x
    refine General.best_mono fun j ↦ ?_
    by_cases hj : j = i
    · simp [hj,R,hi,hv']
    · simp [hj,R]

/-- An upper bound for the unrestricted recursion, with no support restriction. -/
theorem online_le_prophet : General.online I ≤ General.prophet I := by
  suffices ∀ t (S : Finset (Fin n)), S.card = t →
      General.bellman I t S ≤ ∫ x, peak S x ∂Measure.pi I.law by
    simpa [General.online, General.prophet, peak] using this n univ (by simp)
  intro t
  induction t with
  | zero =>
    intro S _
    rw [General.bellman]
    apply integral_nonneg_of_ae
    filter_upwards [General.ae_nonneg I] with x hx
    exact General.best_nonneg (fun i ↦ by split <;> simp [hx i])
  | succ t ih =>
    intro S hs
    rw [General.bellman,General.nextMean]
    apply (div_le_iff₀ (by rw [hs]; positivity)).mpr
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi ↦ peak_step I hi (ih _ (by rw [card_erase_of_mem hi,hs]; rfl))

theorem c_le_one : c_adaptive ≤ 1 := by
  obtain ⟨_,m,hm,J,hp,_⟩ := ratios_nonempty
  exact (c_adaptive_le hm J hp).trans ((div_le_one hp).mpr (online_le_prophet J))

theorem value_le_prophet (k : ℕ) : Flags.value k I ≤ General.prophet I :=
  (value_le_online I k).trans (online_le_prophet I)

theorem ratios_exist (k : ℕ) :
    {r | ∃ (n : ℕ) (_ : 0 < n) (J : General.Instance n),
      0 < General.prophet J ∧ Flags.value k J / General.prophet J = r}.Nonempty := by
  obtain ⟨_,m,hm,J,hp,_⟩ := ratios_nonempty
  exact ⟨_,m,hm,J,hp,rfl⟩

theorem le_D {c : ℝ} {k : ℕ}
    (h : ∀ {m : ℕ}, 0 < m → ∀ J : Instance m, ∃ r : Rule m k, c * prophet J ≤ reward J r.policy) :
    c ≤ Flags.D k := by
  refine le_csInf (ratios_exist k) ?_
  rintro _ ⟨_,hn,J,hp,rfl⟩
  exact (le_div_iff₀ hp).mpr (transfer J (h hn))

/-- At budget zero the possible policies are precisely the first-eligible tables. -/
theorem zero_policy_iff (π : Policy n) :
    (∃ r : Rule n 0, r.policy = π) ↔ ∃ e : FirstEligible n, first e = π := by
  constructor
  · rintro ⟨r,rfl⟩
    have hK : r.K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero r.budget)
    refine ⟨fun t ↦ r.test t ∅, ?_⟩
    funext h
    simp [first,Rule.policy,hK]
  · rintro ⟨e,rfl⟩
    exact ⟨⟨∅,by simp,fun t _ ↦ e t⟩,rfl⟩

private theorem reward_embed (J : Instance n) (π : Policy n) :
    General.reward (General.embed J) π = reward J π := by
  suffices ∀ t S h, General.play (General.embed J) π t S h = play J π t S h from this n _ _
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro S h
    rw [General.play,General.nextMean,play,nextMean]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [ih]
    exact (General.atomic_represents (J i)).integral _

/-- Every instance bounds the worst-case guarantee, including at zero prophet value. -/
theorem D_mul_prophet_le_value (k : ℕ) (hn : 0 < n) :
    Flags.D k * General.prophet I ≤ Flags.value k I := by
  have hl : ∀ r ∈ {r | ∃ (n : ℕ) (_ : 0 < n) (J : General.Instance n),
      0 < General.prophet J ∧ Flags.value k J / General.prophet J = r}, (0:ℝ) ≤ r := by
    rintro _ ⟨_,_,J,hp,rfl⟩
    exact div_nonneg (value_nonneg J k) hp.le
  rcases le_or_gt (General.prophet I) 0 with hp|hp
  · have hd : 0 ≤ Flags.D k := le_csInf (ratios_exist k) hl
    exact (mul_nonpos_of_nonneg_of_nonpos hd hp).trans (value_nonneg I k)
  exact (le_div_iff₀ hp).mp (csInf_le ⟨0,hl⟩ ⟨n,hn,I,hp,rfl⟩)

/-- Dyadic transfer and the finite-support embedding identify the general-law
zero-flag constant with the first-eligible constant, including seed mixtures. -/
theorem D_zero : Flags.D 0 = c_first := by
  apply le_antisymm
  · apply le_c_first
    intro m hm J
    obtain ⟨e,he⟩ := exists_best_table J
    refine ⟨e,?_⟩
    have hd := D_mul_prophet_le_value (General.embed J) 0 hm
    rw [General.prophet_embed] at hd
    refine hd.trans (csSup_le (value_nonempty _ _) ?_)
    rintro _ ⟨r,_,rfl⟩
    obtain ⟨f,hf⟩ := (zero_policy_iff r.policy).mp ⟨r,rfl⟩
    rw [reward_embed,← hf]
    exact he f
  · apply le_D
    intro m hm J
    obtain ⟨e,he⟩ := position_endpoint J hm
    obtain ⟨r,hr⟩ := (zero_policy_iff (first e)).mpr ⟨e,rfl⟩
    exact ⟨r,by rwa [hr]⟩

/-- A single selection of at most k labels. -/
theorem c_adaptive_div_le_D {k : ℕ} (hk : 1 ≤ k) :
    c_adaptive / (1 + 1 / (4*(k:ℝ))) ≤ Flags.D k := by
  apply le_D
  intro m hm J
  obtain ⟨K,hK,d,σ,h⟩ := exists_scheduled J hm hk
  exact ⟨scheduled J K hK d σ,h⟩

/-- Refined guarantee from splitting the budget between two selections. -/
theorem c_adaptive_div_le_D_refined {k m : ℕ} (hm : 1 ≤ m) (hk : m < k) :
    c_adaptive / (1 + (1 + 1/(m:ℝ)) / (8*((k:ℝ)-m))) ≤ Flags.D k := by
  apply le_D
  intro n _ J
  obtain ⟨K,hK,d,σ,h⟩ := exists_refined J hm hk
  exact ⟨scheduled J K hK d σ,h⟩

end ProphetSeparation.Flags
