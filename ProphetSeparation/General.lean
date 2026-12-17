module

public import ProphetSeparation.Bellman
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent general laws in uniformly random order
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace General
open Finset MeasureTheory Filter

/-- Independent known laws with nonnegative offers and finite expected maximum.
Neither bounded supports nor densities are required. Arrival order is uniform
without replacement, independent of the product draw. -/
structure Instance (n : ℕ) where
  law : Fin n → Measure ℝ
  prob : ∀ i, IsProbabilityMeasure (law i)
  nonneg : ∀ i, ∀ᵐ x ∂law i, 0 ≤ x
  finite : Integrable best (Measure.pi law)

attribute [instance] Instance.prob

variable {n : ℕ}

/-- A parametrized rejected history with a fixed list of observed identities. -/
def observe {X : Type} (l : List (Fin n × (X → ℝ))) (x : X) : History n :=
  l.map fun p ↦ (p.1, p.2 x)

/-- Borel decision given the observed values at every fixed sequence of identities.
Equivalently, measurable inputs must give a measurable acceptance event. -/
def Admissible (π : Policy n) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (l : List (Fin n × (X → ℝ))),
    (∀ p ∈ l, Measurable p.2) → ∀ (i : Fin n) (v : X → ℝ), Measurable v →
      MeasurableSet {x | π (observe l x) i (v x) = true}

variable (I : Instance n)

/-- The expected maximum of the independent draws. -/
def prophet : ℝ := ∫ x, best x ∂Measure.pi I.law

/-- Uniform next identity from the remaining set, followed by a fresh independent draw. -/
def nextMean (S : Finset (Fin n)) (f : Fin n → ℝ → ℝ) : ℝ :=
  (∑ i ∈ S, ∫ v, f i v ∂I.law i) / S.card

/-- Payoff recursion for a policy using the history and current observation. -/
def play (π : Policy n) : ℕ → Finset (Fin n) → History n → ℝ
  | 0, _, _ => 0
  | k + 1, S, h => nextMean I S fun i v ↦
      if π h i v then v else play π k (S.erase i) ((i, v) :: h)

def reward (π : Policy n) := play I π n univ []

/-- Continuation values with the public laws and identities known. -/
def bellman : ℕ → Finset (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, S => nextMean I S fun i v ↦ max v (bellman k (S.erase i))

/-- Optimal online value for independent nonnegative laws with finite expected
maximum, in uniform order without replacement. No density or upper bound is needed. -/
def online := bellman I n univ

def optimal : Policy n := fun l i v ↦
  let S := (remaining l).erase i
  decide (bellman I S.card S ≤ v)

theorem remaining_observe {X : Type} (l : List (Fin n × (X → ℝ))) (x y : X) :
    remaining (observe l x) = remaining (observe l y) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [observe, List.map_cons, remaining] at *
    rw [ih]

theorem optimal_admissible : Admissible (optimal I) := by
  intro X _ l _ i v hv
  rcases isEmpty_or_nonempty X with he | hx
  · simp [Set.eq_empty_of_isEmpty]
  let x := Classical.choice hx
  simp only [optimal, decide_eq_true_eq]
  simp_rw [fun y ↦ remaining_observe l y x]
  exact measurableSet_le measurable_const hv

theorem ae_nonneg : ∀ᵐ x ∂Measure.pi I.law, ∀ i, 0 ≤ x i := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval I.law i).quasiMeasurePreserving.ae (I.nonneg i)

theorem le_best (x : Fin n → ℝ) (i : Fin n) : x i ≤ best x := by
  rw [best, dite_eq_left ⟨i, mem_univ i⟩]
  exact le_sup' x (mem_univ i)

theorem integrable_offer (i : Fin n) : Integrable id (I.law i) := by
  apply ((measurePreserving_eval I.law i).integrable_comp measurable_id.aestronglyMeasurable).mp
  refine I.finite.mono' (measurable_pi_apply i).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg I] with x hx
  change ‖x i‖ ≤ best x
  rw [Real.norm_of_nonneg (hx i)]
  exact le_best x i

theorem integrable_step (i : Fin n) (b : ℝ) :
    Integrable (fun v ↦ max v b) (I.law i) := by
  exact (integrable_offer I i).sup (integrable_const b)

/-- Integrating out the independent future values preserves measurability in all
the rejected values. The identities may be fixed arbitrarily. -/
theorem measurable_play {π : Policy n} (hπ : Admissible π) (k : ℕ) (S : Finset (Fin n))
    {X : Type} [MeasurableSpace X] (l : List (Fin n × (X → ℝ)))
    (hl : ∀ p ∈ l, Measurable p.2) :
    Measurable (fun x ↦ play I π k S (observe l x)) := by
  induction k generalizing S X with
  | zero => simp only [play]; exact measurable_const
  | succ k ih =>
    simp only [play, nextMean]
    refine Measurable.div_const (Finset.measurable_sum S (fun i _ ↦ ?_)) _
    let L : List (Fin n × (X × ℝ → ℝ)) := l.map fun p ↦ (p.1, p.2 ∘ Prod.fst)
    have hm : ∀ p ∈ L, Measurable p.2 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (hl q hq).comp measurable_fst
    have hs := hπ L hm i Prod.snd measurable_snd
    have hf := ih (S.erase i) ((i, Prod.snd) :: L) (by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact measurable_snd
      exact hm _ hp)
    have hb : Measurable fun x : X × ℝ ↦ if π (observe L x) i x.2 then x.2 else
        play I π k (S.erase i) (observe ((i, Prod.snd) :: L) x) :=
      Measurable.ite hs measurable_snd hf
    have ht := hb.stronglyMeasurable.integral_prod_right' (ν := I.law i)
    simp only [observe, L, List.map_cons, List.map_map, Function.comp_def] at ht ⊢
    exact ht.measurable

theorem measurable_branch {π : Policy n} (hπ : Admissible π) (k : ℕ) (S : Finset (Fin n))
    (h : History n) (i : Fin n) :
    Measurable (fun v ↦ if π h i v then v else play I π k (S.erase i) ((i, v) :: h)) := by
  let L : List (Fin n × (ℝ → ℝ)) := h.map fun p ↦ (p.1, fun _ ↦ p.2)
  have hm : ∀ p ∈ L, Measurable p.2 := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact measurable_const
  have hs := hπ L hm i id measurable_id
  have hf := measurable_play I hπ k (S.erase i) ((i, id) :: L) (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact measurable_id
    exact hm _ hp)
  have hb : Measurable fun x ↦ if π (observe L x) i x then x else
      play I π k (S.erase i) (observe ((i, id) :: L) x) :=
    Measurable.ite hs measurable_id hf
  simpa [observe, L, List.map_map, Function.comp_def] using hb

theorem play_nonneg (π : Policy n) (k : ℕ) (S : Finset (Fin n)) (h : History n) :
    0 ≤ play I π k S h := by
  induction k generalizing S h with
  | zero => simp [play]
  | succ k ih =>
    rw [play, nextMean]
    refine div_nonneg (sum_nonneg fun i _ ↦ integral_nonneg_of_ae ?_) (Nat.cast_nonneg _)
    filter_upwards [I.nonneg i] with v hv
    split
    · exact hv
    exact ih _ _

theorem play_le_bellman {π : Policy n} (hπ : Admissible π)
    (k : ℕ) (S : Finset (Fin n)) (h : History n) :
    play I π k S h ≤ bellman I k S := by
  induction k generalizing S h with
  | zero => simp [play, bellman]
  | succ k ih =>
    rw [play, bellman, nextMean, nextMean]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
    let f (v : ℝ) := if π h i v then v else play I π k (S.erase i) ((i, v) :: h)
    have hf (v : ℝ) : f v ≤ max v (bellman I k (S.erase i)) := by
      dsimp only [f]
      split
      · exact le_max_left _ _
      exact (ih _ _).trans (le_max_right _ _)
    have hg := integrable_step I i (bellman I k (S.erase i))
    have hi : Integrable f (I.law i) := by
      refine hg.mono' (measurable_branch I hπ k S h i).aestronglyMeasurable ?_
      filter_upwards [I.nonneg i] with v hv
      have hp : 0 ≤ f v := by
        dsimp only [f]
        split
        · exact hv
        exact play_nonneg I π _ _ _
      rw [Real.norm_of_nonneg hp]
      exact hf v
    exact integral_mono hi hg hf

/-- The Bellman value dominates every measurable policy on the observed prefix. -/
theorem reward_le_online {π : Policy n} (hπ : Admissible π) : reward I π ≤ online I := by
  exact play_le_bellman I hπ n univ []

theorem optimal_play (k : ℕ) (h : History n) (hk : (remaining h).card = k) :
    play I (optimal I) k (remaining h) h = bellman I k (remaining h) := by
  induction k generalizing h with
  | zero => simp [play, bellman]
  | succ k ih =>
    rw [play, bellman, nextMean, nextMean]
    congr 1
    refine sum_congr rfl fun i hi ↦ integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hc : ((remaining h).erase i).card = k := by rw [card_erase_of_mem hi, hk]; rfl
    have he := ih ((i, v) :: h) hc
    rw [remaining] at he
    simp only [he, optimal, hc, decide_eq_true_eq]
    split
    · next hle => rw [max_eq_left hle]
    · next hlt => rw [max_eq_right (le_of_not_ge hlt)]

/-- The optimum is attained with independent nonnegative laws and finite expected
maximum, in uniform order without replacement. No density or upper bound is needed. -/
theorem optimal_reward : reward I (optimal I) = online I := by
  exact optimal_play I n [] (by simp [remaining])

theorem online_nonneg : 0 ≤ online I := by
  rw [← optimal_reward]
  exact play_nonneg I _ n univ []

/-- The full-information online value is the supremum of admissible policy rewards. -/
theorem online_eq_sSup : online I = sSup {r | ∃ π, Admissible π ∧ reward I π = r} := by
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨optimal I, optimal_admissible I, optimal_reward I⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact reward_le_online I hπ

end General

end ProphetSeparation
