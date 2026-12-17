module

public import ProphetSeparation.Flags.Witness
import Mathlib.Tactic.Linarith

/-!
# Dyadic transfer for flag policies

Round only inputs to the test. A successful test receives the true offer.
The designation and the table may depend on the rounded instance.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Flags
open Finset MeasureTheory

variable {n k : ℕ} (I : General.Instance n)

theorem value_nonempty (k : ℕ) :
    {y | ∃ r : Rule n k, General.Admissible r.policy ∧ General.reward I r.policy = y}.Nonempty := by
  let r : Rule n k := ⟨∅, by simp, fun _ _ _ _ ↦ false⟩
  exact ⟨_,r,by intro X m l hl i v hv; simp [Rule.policy,r],rfl⟩

theorem payoff_le {r : Rule n k} (h : General.Admissible r.policy) :
    General.reward I r.policy ≤ Flags.value k I := by
  refine le_csSup ⟨General.online I, ?_⟩ ⟨r,h,rfl⟩
  rintro _ ⟨s,hs,rfl⟩
  exact General.reward_le_online I hs

theorem value_nonneg (k : ℕ) : 0 ≤ Flags.value k I := by
  obtain ⟨_,r,h,rfl⟩ := value_nonempty I k
  exact (General.play_nonneg I r.policy n univ []).trans (payoff_le I h)

theorem value_le_online (k : ℕ) : Flags.value k I ≤ General.online I := by
  refine csSup_le (value_nonempty I k) ?_
  rintro _ ⟨r,h,rfl⟩
  exact General.reward_le_online I h

def Rule.rounded (r : Rule n k) (j : ℕ) : Rule n k :=
  ⟨r.K,r.budget,fun t F i v ↦ r.test t F i (General.cut j v)⟩

theorem Rule.admissible (r : Rule n k) (j : ℕ) :
    General.Admissible (r.rounded j).policy := by
  intro X _ l _ i v hv
  rcases isEmpty_or_nonempty X with he | hx
  · simp [Set.eq_empty_of_isEmpty]
  let x := Classical.choice hx
  let g (s : ℕ) := r.test l.length (r.K \ remaining (General.observe l x)) i (s/(2:ℝ)^j)
  have hg : Measurable g := measurable_of_countable _
  have hm : Measurable fun y ↦ min ⌊v y * 2^j⌋₊ (j*2^j) :=
    (hv.mul_const ((2:ℝ)^j)).nat_floor.min measurable_const
  simp only [policy,rounded]
  simp_rw [fun y ↦ General.remaining_observe l y x]
  simpa only [Function.comp_def, g, General.observe, List.length_map, General.cut, Set.preimage, Set.mem_singleton_iff]
    using (hg.comp hm) (measurableSet_singleton true)

private theorem integral_cut {J : Instance n} (j : ℕ)
    (h : ∀ i, General.Represents (General.rounded I j i) (J i)) (i : Fin n) (f : ℝ → ℝ) :
    (J i).mean f = ∫ v, f (General.cut j v) ∂I.law i := by
  have hi : IntegrableOn f ((J i).support : Set ℝ) (General.rounded I j i) :=
    IntegrableOn.finset
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (h i).almost] at hi
  rw [← (h i).integral, General.rounded,
    integral_map (General.cut_measurable j).aemeasurable hi.aestronglyMeasurable]

private theorem integrable_cut {J : Instance n} (j : ℕ)
    (h : ∀ i, General.Represents (General.rounded I j i) (J i)) (i : Fin n) (f : ℝ → ℝ) :
    Integrable (fun v ↦ f (General.cut j v)) (I.law i) := by
  have hi : IntegrableOn f ((J i).support : Set ℝ) (General.rounded I j i) :=
    IntegrableOn.finset
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (h i).almost] at hi
  exact hi.comp_measurable (General.cut_measurable j)

private theorem branch {π : Policy n} (hπ : General.Admissible π) (t : ℕ)
    (S : Finset (Fin n)) (l : History n) (i : Fin n) :
    Integrable (fun v ↦ if π l i v then v else General.play I π t (S.erase i) ((i,v)::l))
      (I.law i) := by
  refine (General.integrable_step I i (General.bellman I t (S.erase i))).mono'
    (General.measurable_branch I hπ t S l i).aestronglyMeasurable ?_
  filter_upwards [I.nonneg i] with v hv
  split
  · rw [Real.norm_of_nonneg hv]; exact le_max_left _ _
  · rw [Real.norm_of_nonneg (General.play_nonneg I π _ _ _)]
    exact (General.play_le_bellman I hπ _ _ _).trans (le_max_right _ _)

theorem rounded_play {J : Instance n} (j : ℕ)
    (h : ∀ i, General.Represents (General.rounded I j i) (J i)) (r : Rule n k)
    (t : ℕ) (S : Finset (Fin n)) (a b : History n)
    (hl : a.length = b.length) (hr : remaining a = remaining b) :
    play J r.policy t S a ≤ General.play I (r.rounded j).policy t S b := by
  induction t generalizing S a b with
  | zero => exact le_rfl
  | succ t ih =>
    rw [play, nextMean, General.play, General.nextMean]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
    rw [integral_cut I j h]
    refine integral_mono_ae ?_ (branch I (r.admissible j) t S b i) ?_
    · exact integrable_cut I j h i (fun v ↦ if r.policy a i v then v else
        play J r.policy t (S.erase i) ((i,v)::a))
    · filter_upwards [I.nonneg i] with v hv
      have he : r.policy a i (General.cut j v) = (r.rounded j).policy b i v := by
        simp only [Rule.policy,Rule.rounded,hl,hr]
      rw [he]
      split
      · exact General.cut_le j hv
      · exact ih _ _ _ (by simp [hl]) (by simp [remaining,hr])

theorem transfer {c : ℝ} (h : ∀ J : Instance n, ∃ r : Rule n k, c * prophet J ≤ reward J r.policy) :
    c * General.prophet I ≤ Flags.value k I := by
  refine le_of_tendsto ((General.limit_prophet I).const_mul c)
    (Filter.Eventually.of_forall fun j ↦ ?_)
  obtain ⟨J,hJ⟩ := General.rounded_finite I j
  obtain ⟨r,hr⟩ := h J
  rw [← General.rounded_prophet I j hJ]
  exact hr.trans ((rounded_play I j hJ r n univ [] [] rfl rfl).trans
    (payoff_le I (r.admissible j)))

end ProphetSeparation.Flags
