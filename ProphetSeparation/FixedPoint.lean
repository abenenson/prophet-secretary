module

public import ProphetSeparation.Soundness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic.Linarith

/-!
# Simultaneous activation windows by monotone inversion

The variables are durations indexed by identity and own value. Longer durations
decrease survival, so they increase the durations required for any given payment
probabilities. A temporary positive floor makes the inverse well defined on a
complete lattice. The product of survivals will certify that no floor binds.
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace Clock

open Finset Set Filter
open scoped Topology

/-- Monotone inversion in a box. All target equations are imposed simultaneously. -/
theorem inverse_fixedPoint {α β : Type} {L : ℝ} (hL : 0 ≤ L)
    (F : (α → β → ℝ) → α → ℝ → ℝ) (p : α → β → ℝ)
    (hcont : ∀ x i, Continuous (F x i))
    (hinc : ∀ x i, StrictMono (F x i))
    (hdec : ∀ x y, x ≤ y → ∀ i t, 0 ≤ t → F y i t ≤ F x i t)
    (hrange : ∀ x i v, p i v ∈ Icc (F x i 0) (F x i L)) :
    ∃ x : α → β → ℝ, (∀ i v, x i v ∈ Icc 0 L) ∧ ∀ i v, F x i (x i v) = p i v := by
  let : Fact (0 ≤ L) := ⟨hL⟩
  let D := α → β → Set.Icc (0 : ℝ) L
  let coeD : D → α → β → ℝ := fun x i v ↦ x i v
  have hex (x : D) (i : α) (v : β) :
      ∃ t : Set.Icc (0 : ℝ) L, F (coeD x) i t = p i v := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hL (hcont (coeD x) i).continuousOn
      (hrange (coeD x) i v)
    exact ⟨⟨t, ht⟩, he⟩
  let next : D → D := fun x i v ↦ (hex x i v).choose
  have spec (x : D) (i : α) (v : β) : F (coeD x) i (next x i v) = p i v :=
    (hex x i v).choose_spec
  have hm : Monotone next := by
    intro x y hxy i v
    change (next x i v : ℝ) ≤ (next y i v : ℝ)
    apply (hinc (coeD y) i).le_iff_le.mp
    rw [spec, ← spec x]
    exact hdec _ _ (fun j u ↦ hxy j u) i _ (next x i v).property.1
  let T : D →o D := ⟨next, hm⟩
  refine ⟨coeD T.lfp, fun i v ↦ (T.lfp i v).property, ?_⟩
  intro i v
  have he : next T.lfp = T.lfp := T.map_lfp
  simpa only [he] using spec T.lfp i v

variable {n : ℕ} (I : Instance n) (x : Fin n → ℝ → ℝ) (δ : ℝ)

/-- Survival with a temporary lower bound. -/
def safe (i : Fin n) (t : ℝ) : ℝ := max δ (survival I x i t)

/-- Floored product for all competing identities. -/
def rivals (i : Fin n) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, safe I x δ j t

/-- Cumulative survival of the competing identities. -/
def integralOfRivals (i : Fin n) (t : ℝ) : ℝ := ∫ u in 0..t, rivals I x δ i u

theorem safe_continuous (i : Fin n) : Continuous (safe I x δ i) := by
  exact continuous_const.max (survival_continuous I x i)

theorem rivals_continuous (i : Fin n) : Continuous (rivals I x δ i) := by
  exact continuous_finsetProd _ fun j _ ↦ safe_continuous I x δ j

theorem survival_mono (i : Fin n) : Monotone (survival I x i) := by
  intro s t hst
  unfold survival Law.mean
  exact sub_le_sub le_rfl (sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub le_rfl hst) le_rfl) ((I i).mass_nonneg v hv))

theorem survival_antitone {y : Fin n → ℝ → ℝ} (h : x ≤ y) (i : Fin n) (t : ℝ) :
    survival I y i t ≤ survival I x i t := by
  unfold survival Law.mean
  exact sub_le_sub le_rfl (sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub (h i v) le_rfl) le_rfl) ((I i).mass_nonneg v hv))

theorem rivals_lower (hδ : 0 ≤ δ) (i : Fin n) (t : ℝ) :
    δ ^ (n - 1) ≤ rivals I x δ i t := by
  calc
    _ = ∏ _j ∈ Finset.univ.erase i, δ := by simp [card_erase_of_mem]
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ hδ) fun _ _ ↦ le_max_left _ _

theorem integralOfRivals_antitone (hδ : 0 ≤ δ) {y : Fin n → ℝ → ℝ} (h : x ≤ y)
    (i : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    integralOfRivals I y δ i t ≤ integralOfRivals I x δ i t := by
  apply intervalIntegral.integral_mono_on ht
    ((rivals_continuous I y δ i).intervalIntegrable _ _)
    ((rivals_continuous I x δ i).intervalIntegrable _ _)
  intro u _
  apply prod_le_prod₀ (fun _ _ ↦ hδ.trans (le_max_left _ _))
  exact fun j _ ↦ max_le_max le_rfl (survival_antitone I x h j u)

theorem integralOfRivals_lower (hδ : 0 ≤ δ) (i : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    t * δ ^ (n - 1) ≤ integralOfRivals I x δ i t := by
  calc
    _ = ∫ _u in (0 : ℝ)..t, δ ^ (n - 1) := by simp [intervalIntegral.integral_const]
    _ ≤ _ := intervalIntegral.integral_mono_on ht intervalIntegrable_const
      ((rivals_continuous I x δ i).intervalIntegrable _ _) fun u _ ↦ rivals_lower I x δ hδ i u

/-- A simultaneous solution with a temporary survival floor and a finite horizon. -/
theorem safe_windows {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ) (w : Selector n) :
    ∃ x : Fin n → ℝ → ℝ, (∀ i v, x i v ∈ Icc 0 (1 / δ ^ (n - 1))) ∧
      ∀ i v, integralOfRivals I x δ i (x i v) = c * choiceProb I w i v := by
  have hp : 0 < δ ^ (n - 1) := pow_pos hδ _
  have hL := div_nonneg (show (0 : ℝ) ≤ 1 from zero_le_one) hp.le
  refine inverse_fixedPoint hL (fun z ↦ integralOfRivals I z δ)
    (fun i v ↦ c * choiceProb I w i v) ?_ ?_ ?_ ?_
  · intro z i
    exact (intervalIntegral.differentiable_integral_of_continuous
      (rivals_continuous I z δ i)).continuous
  · intro z i
    have hf := rivals_continuous I z δ i
    refine strictMono_of_hasDerivAt_pos (f' := rivals I z δ i) ?_
      (fun t ↦ hp.trans_le (rivals_lower I z δ hδ.le i t))
    intro t
    exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  · exact fun z _ h ↦ integralOfRivals_antitone I z δ hδ.le h
  · intro z i v
    obtain ⟨hl, hu⟩ := choiceProb_mem I w i v
    constructor
    · simpa [integralOfRivals] using mul_nonneg hc.1 hl
    · have he := integralOfRivals_lower I z δ hδ.le i _ hL
      rw [div_mul_cancel₀ _ hp.ne'] at he
      exact (mul_le_mul_of_nonneg_right hc.2 hl).trans (by rw [one_mul]; exact hu.trans he)


/-- Product of the floored survivals. -/
def stock (t : ℝ) : ℝ := ∏ i, safe I x δ i t

/-- Total area credited to all own-value types up to time `t`. -/
def credit (t : ℝ) : ℝ :=
  ∑ i, (I i).mean fun v ↦ partialArea (rivals I x δ i) (x i v) t

/-- Right slope of a floored survival. Equality belongs to the increasing side. -/
def safeRate (i : Fin n) (t : ℝ) : ℝ :=
  if δ ≤ survival I x i t then rate I x i t else 0

theorem rate_nonneg (i : Fin n) (t : ℝ) : 0 ≤ rate I x i t := by
  unfold rate Law.mean
  refine sum_nonneg fun v hv ↦ mul_nonneg ((I i).mass_nonneg v hv) ?_
  by_cases h : t < x i v <;> simp [h]

theorem safe_deriv (i : Fin n) (t : ℝ) :
    HasDerivWithinAt (safe I x δ i) (safeRate I x δ i t) (Ici t) t := by
  unfold safeRate
  split
  · next h =>
    apply (survival_deriv I x i t).congr_of_mem _ le_rfl
    exact fun u hu ↦ max_eq_right (h.trans (survival_mono I x i hu))
  · next h =>
    apply (hasDerivWithinAt_const t (Ici t) δ).congr_of_eventuallyEq_of_mem _ le_rfl
    have he : ∀ᶠ u in 𝓝 t, survival I x i u < δ :=
      (survival_continuous I x i).continuousAt (gt_mem_nhds (lt_of_not_ge h))
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with u hu
    exact max_eq_left hu.le

theorem stock_deriv (t : ℝ) :
    HasDerivWithinAt (stock I x δ) (∑ i, rivals I x δ i t * safeRate I x δ i t) (Ici t) t := by
  unfold stock rivals
  simpa only [smul_eq_mul] using HasDerivWithinAt.fun_finsetProd (u := Finset.univ)
    (fun i _ ↦ safe_deriv I x δ i t)

theorem credit_deriv (t : ℝ) :
    HasDerivWithinAt (credit I x δ) (∑ i, rivals I x δ i t * rate I x i t) (Ici t) t := by
  unfold credit
  refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
  have he : rivals I x δ i t * rate I x i t =
      (I i).mean (fun v ↦ if t < x i v then rivals I x δ i t else 0) := by
    unfold rate Law.mean
    rw [Finset.mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hv : t < x i v <;> simp [hv, mul_comm]
  rw [he]
  exact (I i).right_deriv (f := fun v ↦ partialArea (rivals I x δ i) (x i v))
    fun _ _ ↦ partialArea_deriv (rivals_continuous I x δ i) _ _

/-- The growth of the product cannot exceed total credited area. Clipping can
only decrease the derivative at any fixed nonnegative family of rival factors. -/
theorem stock_le_credit (hδ : 0 ≤ δ) (hx : ∀ i v, 0 ≤ x i v) {t : ℝ} (ht : 0 ≤ t) :
    stock I x δ t ≤ stock I x δ 0 + credit I x δ t := by
  have hs : Continuous (stock I x δ) :=
    continuous_finsetProd _ fun i _ ↦ safe_continuous I x δ i
  have hc : Continuous (credit I x δ) := by
    unfold credit Law.mean
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun v _ ↦
      continuous_const.mul (partialArea_continuous (rivals_continuous I x δ i) (x i v))
  have h0 : credit I x δ 0 = 0 := by
    have hm (i : Fin n) (v : ℝ) : min 0 (x i v) = 0 := min_eq_left (hx i v)
    simp [credit, partialArea, Law.mean, hm]
  refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (B := fun u ↦ stock I x δ 0 + credit I x δ u)
    hs.continuousOn (fun u _ ↦ stock_deriv I x δ u) (by simp [h0])
    (continuous_const.add hc).continuousOn (fun u _ ↦ (credit_deriv I x δ u).const_add _)
    ?_ ⟨ht, le_rfl⟩
  intro u _
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
    ((pow_nonneg hδ _).trans (rivals_lower I x δ hδ i u))
  unfold safeRate
  split
  · exact le_rfl
  · exact rate_nonneg I x i u

theorem survival_le_one (i : Fin n) (t : ℝ) : survival I x i t ≤ 1 := by
  exact sub_le_self _ (sum_nonneg fun v hv ↦
    mul_nonneg ((I i).mass_nonneg v hv) (le_max_right _ _))

theorem stock_le_safe (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) (t : ℝ) :
    stock I x δ t ≤ safe I x δ i t := by
  have hp (j : Fin n) : 0 ≤ safe I x δ j t := hδ.1.trans (le_max_left _ _)
  unfold stock
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_right (hp i) (prod_le_one₀ (fun j _ ↦ hp j)
    (fun j _ ↦ max_le hδ.2 (survival_le_one I x j t)))

theorem survival_end {T : ℝ} (hx : ∀ i v, x i v ≤ T) (i : Fin n) :
    survival I x i T = 1 := by
  have he (v : ℝ) : max (x i v - T) 0 = 0 := max_eq_right (sub_nonpos.mpr (hx i v))
  simp [survival, Law.mean, he]


variable {c T : ℝ} (w : Selector n)

private theorem credit_end (hu : ∀ i v, x i v ≤ T)
    (he : ∀ i v, integralOfRivals I x δ i (x i v) = c * choiceProb I w i v) :
    credit I x δ T = c := by
  calc
    _ = c * ∑ i, (I i).mean (choiceProb I w i) := by
      unfold credit
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      unfold Law.mean
      rw [Finset.mul_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      have hv : partialArea (rivals I x δ i) (x i v) T = c * choiceProb I w i v := by
        rw [partialArea, min_eq_right (hu i v)]
        exact he i v
      simp only [hv, mul_left_comm]
    _ = c := by rw [choice_total, mul_one]

/-- The survival floor is strictly inactive for any simultaneous solution if it
is smaller than the unallocated probability. -/
theorem floor_inactive (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hsmall : δ < 1 - c)
    (hT : 0 ≤ T) (hx : ∀ i v, x i v ∈ Set.Icc 0 T)
    (he : ∀ i v, integralOfRivals I x δ i (x i v) = c * choiceProb I w i v)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : 1 - c ≤ survival I x i t := by
  have hu : ∀ i v, x i v ≤ T := fun j v ↦ (hx j v).2
  have hf (j : Fin n) : safe I x δ j T = 1 := by
    rw [safe, survival_end I x hu, max_eq_right hδ.2]
  have hs : stock I x δ T = 1 := by simp [stock, hf]
  have hb := stock_le_credit I x δ hδ.1 (fun j v ↦ (hx j v).1) hT
  rw [hs, credit_end I x δ w hu he] at hb
  have hl : 1 - c ≤ safe I x δ i 0 :=
    (sub_le_iff_le_add.mpr hb).trans (stock_le_safe I x δ hδ i 0)
  exact (le_of_not_gt fun h ↦ (max_lt hsmall h).not_ge hl).trans (survival_mono I x i ht)

/-- Simultaneous exact typewise probabilities on a finite, initially unrestricted
horizon. Every survival stays uniformly positive. -/
theorem windows_exist (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    ∃ (T : ℝ) (z : Fin n → ℝ → ℝ), 0 ≤ T ∧ (∀ i v, z i v ∈ Set.Icc 0 T) ∧
      (∀ i v, area I z i (z i v) = c * choiceProb I w i v) ∧
      ∀ i t, 0 ≤ t → 1 - c ≤ survival I z i t := by
  let ε := (1 - c) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hc.2)
  have hsmall : ε < 1 - c := half_lt_self (sub_pos.mpr hc.2)
  have hbox : ε ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hε.le, hsmall.le.trans (sub_le_self 1 hc.1)⟩
  obtain ⟨z, hz, he⟩ := safe_windows I ε ⟨hc.1, hc.2.le⟩ hε w
  have hT : 0 ≤ 1 / ε ^ (n - 1) := div_nonneg zero_le_one (pow_nonneg hε.le _)
  have hl := floor_inactive I z ε w hbox hsmall hT hz he
  refine ⟨_, z, hT, hz, ?_, fun i _ ht ↦ hl i ht⟩
  intro i v
  rw [← he i v]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (hz i v).1] at hu
  exact prod_congr rfl fun j _ ↦ (max_eq_right (hsmall.le.trans (hl j hu.1))).symm

end Clock

end ProphetSeparation
