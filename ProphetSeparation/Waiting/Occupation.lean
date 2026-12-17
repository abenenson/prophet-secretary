module

public import ProphetSeparation.Waiting.Deletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Occupations of the optimal waiting rule

At a tie the optimal rule accepts. Thus its pass probability is right
continuous in calendar time. `volume_deriv` differentiates the accumulated
reward of a running payment, with no derivative of the decision itself.
The specializations `waitVol` and `reachVol` use the same recursion.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date
open scoped Topology

/-- The optimal rule declines precisely below the continuation threshold. -/
def decline (S : Finset (Fin n)) (i : Fin n) (x t : ℝ) : ℝ :=
  if x < val I d (S.erase i) (1-t) then 1 else 0

/-- Average probability of a decline at the indicated calendar date. -/
def prob (S : Finset (Fin n)) (i : Fin n) (t : ℝ) :=
  (I i).mean fun x ↦ decline I d S i x t

/-- Accumulated running reward until acceptance or expiry, with recursion fuel. -/
def volumeAux (f : Finset (Fin n) → ℝ → ℝ) : ℕ → Finset (Fin n) → ℝ → ℝ
  | 0, S, t => ∫ u in t..1, f S u
  | k+1, S, t => ∫ u in t..1, f S u + ∑ i ∈ S,
      prob I d S i u * volumeAux f k (S.erase i) u

/-- Accumulated payment for a given source term in the scaled recursion. -/
def occupation (f : Finset (Fin n) → ℝ → ℝ) (S : Finset (Fin n)) :=
  volumeAux I d f S.card S

/-- Expected elapsed time multiplied by the volume of future dates. -/
def waitVol := occupation I d (fun S t ↦ (1-t)^S.card)

/-- Arrival density at the given label before accounting for earlier rejections. -/
def firstAt (i : Fin n) (S : Finset (Fin n)) (t : ℝ) : ℝ :=
  if i ∈ S then (1-t)^(S.card-1) else 0

/-- Probability of reaching a given label multiplied by the volume of future dates. -/
def reachVol (i : Fin n) := occupation I d (firstAt i)

variable {S T : Finset (Fin n)} {t : ℝ}


theorem prob_mem (S : Finset (Fin n)) (i : Fin n) (t : ℝ) :
    prob I d S i t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mean_nn _ fun x _ ↦ ?_, le_trans ?_ (mean_const (I i) 1).le⟩
  · unfold decline
    split <;> simp
  · refine mean_mono _ fun x _ ↦ ?_
    unfold decline
    split <;> simp

theorem prob_mono (hst : S ⊆ T) (i : Fin n) (ht : t ≤ 1) :
    prob I d S i t ≤ prob I d T i t := by
  refine mean_mono _ fun x _ ↦ ?_
  have h := val_mono_set I d (sub_nonneg.mpr ht) (erase_subset_erase i hst)
  unfold decline
  split_ifs <;> linarith

theorem reg_prob (hd : 0 ≤ d) (S : Finset (Fin n)) (i : Fin n) :
    Regular (prob I d S i) := by
  refine reg_mean _ fun x _ ↦ ?_
  let v := fun u ↦ val I d (S.erase i) (1-u)
  have hc : Continuous v := (cont_val I d _).comp (continuous_const.sub continuous_id')
  refine ⟨Measurable.ite (measurableSet_lt measurable_const hc.measurable)
    measurable_const measurable_const, ?_, ?_⟩
  · intro u
    by_cases h : x < v u
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ (ite_eq_left h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually
        (lt_mem_nhds h))] with y hy
      exact ite_eq_left hy
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (ite_eq_right h)
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact ite_eq_right (not_lt.mpr ((val_mono_time I d hd (S.erase i)
        (sub_le_sub_left hy 1)).trans (not_lt.mp h)))
  · exact fun _ _ ↦ ⟨1, fun t _ ↦ by unfold decline; split <;> simp⟩

variable (f : Finset (Fin n) → ℝ → ℝ)

theorem cont_volumeAux (hd : 0 ≤ d) (hf : ∀ S, Continuous (f S))
    (k : ℕ) (S : Finset (Fin n)) : Continuous (volumeAux I d f k S) := by
  induction k generalizing S with
  | zero =>
    have he : volumeAux I d f 0 S = fun t ↦ -(∫ u in (1 : ℝ)..t, f S u) := by
      funext t
      rw [volumeAux, intervalIntegral.integral_symm]
    rw [he]
    exact ((regular_of_continuous (hf S)).primitive 1).neg
  | succ k ih =>
    let g := fun u ↦ f S u + ∑ i ∈ S, prob I d S i u * volumeAux I d f k (S.erase i) u
    have hg : Regular g := (regular_of_continuous (hf S)).add
      (reg_sum fun i _ ↦ (reg_prob I d hd S i).mul (regular_of_continuous (ih _)))
    have he : volumeAux I d f (k+1) S = fun t ↦ -(∫ u in (1 : ℝ)..t, g u) := by
      funext t
      rw [volumeAux, intervalIntegral.integral_symm]
    rw [he]
    exact (hg.primitive 1).neg

theorem occupation_eq (S : Finset (Fin n)) (t : ℝ) :
    occupation I d f S t = ∫ u in t..1, f S u +
      ∑ i ∈ S, prob I d S i u * occupation I d f (S.erase i) u := by
  unfold occupation
  cases hk : S.card with
  | zero => simp [card_eq_zero.mp hk, volumeAux]
  | succ k =>
    rw [volumeAux]
    refine intervalIntegral.integral_congr fun u _ ↦ congrArg (_ + ·)
      (sum_congr rfl fun i hi ↦ ?_)
    rw [card_erase_of_mem hi, hk, Nat.succ_sub_one]

theorem occupation_one (S : Finset (Fin n)) : occupation I d f S 1 = 0 := by
  rw [occupation_eq, intervalIntegral.integral_same]

theorem cont_occupation (hd : 0 ≤ d) (hf : ∀ S, Continuous (f S))
    (S : Finset (Fin n)) : Continuous (occupation I d f S) := by
  exact cont_volumeAux I d f hd hf _ _

theorem volume_deriv (hd : 0 ≤ d) (hf : ∀ S, Continuous (f S)) (S : Finset (Fin n)) (t : ℝ) :
    HasDerivWithinAt (occupation I d f S)
      (-(f S t + ∑ i ∈ S, prob I d S i t * occupation I d f (S.erase i) t)) (Ici t) t := by
  let g := fun u ↦ f S u + ∑ i ∈ S, prob I d S i u * occupation I d f (S.erase i) u
  have hg : Regular g := (regular_of_continuous (hf S)).add
    (reg_sum fun i _ ↦ (reg_prob I d hd S i).mul
      (regular_of_continuous (cont_occupation I d f hd hf _)))
  have he : occupation I d f S = fun u ↦ -(∫ s in (1 : ℝ)..u, g s) := by
    funext u
    rw [occupation_eq, intervalIntegral.integral_symm]
  rw [he]
  exact (hg.deriv 1 t).neg

theorem occupation_nn (hf : ∀ S u, u ≤ 1 → 0 ≤ f S u)
    (S : Finset (Fin n)) (ht : t ≤ 1) : 0 ≤ occupation I d f S t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rw [occupation_eq]
    refine intervalIntegral.integral_nonneg ht fun u hu ↦ add_nonneg (hf _ _ hu.2)
      (sum_nonneg fun i hi ↦ mul_nonneg (prob_mem I d S i u).1 ?_)
    exact ih _ (erase_ssubset hi) hu.2

theorem wait_nn (S : Finset (Fin n)) (ht : t ≤ 1) : 0 ≤ waitVol I d S t := by
  exact occupation_nn I d _ (fun _ _ h ↦ pow_nonneg (sub_nonneg.mpr h) _) S ht

theorem reach_nn (i : Fin n) (S : Finset (Fin n)) (ht : t ≤ 1) :
    0 ≤ reachVol I d i S t := by
  refine occupation_nn I d _ ?_ S ht
  intro R u hu
  unfold firstAt
  split
  · exact pow_nonneg (sub_nonneg.mpr hu) _
  · exact le_rfl

@[simp] theorem reach_absent {i : Fin n} (hi : i ∉ S) (t : ℝ) :
    reachVol I d i S t = 0 := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rw [reachVol, occupation_eq]
    have he (u) : (∑ j ∈ S, prob I d S j u * occupation I d (firstAt i) (S.erase j) u) = 0 := by
      refine sum_eq_zero fun j hj ↦ mul_eq_zero_of_right _ ?_
      exact ih _ (erase_ssubset hj) (notMem_mono (erase_subset _ _) hi) u
    simp only [he, add_zero]
    simp [firstAt, hi]

theorem cont_firstAt (i : Fin n) (S : Finset (Fin n)) : Continuous (firstAt i S) := by
  unfold firstAt
  split_ifs <;> fun_prop

theorem wait_deriv (hd : 0 ≤ d) (S : Finset (Fin n)) (t : ℝ) :
    HasDerivWithinAt (waitVol I d S)
      (-((1-t)^S.card + ∑ i ∈ S, prob I d S i t * waitVol I d (S.erase i) t))
      (Ici t) t := by
  exact volume_deriv I d _ hd (fun _ ↦ by fun_prop) S t

theorem reach_deriv (hd : 0 ≤ d) {i : Fin n} (hi : i ∈ S) (t : ℝ) :
    HasDerivWithinAt (reachVol I d i S)
      (-((1-t)^(S.card-1) + ∑ j ∈ S.erase i,
        prob I d S j t * reachVol I d i (S.erase j) t)) (Ici t) t := by
  have he := volume_deriv I d (firstAt i) hd (cont_firstAt i) S t
  change HasDerivWithinAt (reachVol I d i S)
    (-(firstAt i S t + ∑ j ∈ S, prob I d S j t * reachVol I d i (S.erase j) t)) _ _ at he
  rw [← add_sum_erase _ _ hi, reach_absent I d (notMem_erase _ _), mul_zero, zero_add,
    firstAt, ite_eq_left hi] at he
  exact he

/-- Compare functions with right derivatives and a common terminal bound. -/
theorem backward {a b : ℝ} {F G F' G' : ℝ → ℝ} (hab : a ≤ b)
    (hf : Continuous F) (hg : Continuous G)
    (df : ∀ u ∈ Ico a b, HasDerivWithinAt F (F' u) (Ici u) u)
    (dg : ∀ u ∈ Ico a b, HasDerivWithinAt G (G' u) (Ici u) u)
    (he : F b ≤ G b) (h : ∀ u ∈ Ico a b, G' u ≤ F' u) : F a ≤ G a := by
  have hh := image_le_of_deriv_right_le_deriv_boundary (a := a) (b := b)
    (f := fun u ↦ F a + G u) (B := fun u ↦ G a + F u)
    (continuous_const.add hg).continuousOn (fun u hu ↦ (dg u hu).const_add _)
    (add_comm _ _).le (continuous_const.add hf).continuousOn
    (fun u hu ↦ (df u hu).const_add _) h (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  linarith only [hh, he]

theorem cont_wait (hd : 0 ≤ d) (S : Finset (Fin n)) : Continuous (waitVol I d S) := by
  exact cont_occupation I d _ hd (fun _ ↦ by fun_prop) S

theorem cont_reach (hd : 0 ≤ d) (i : Fin n) (S : Finset (Fin n)) :
    Continuous (reachVol I d i S) := by
  exact cont_occupation I d _ hd (cont_firstAt i) S

@[simp] theorem wait_one (S : Finset (Fin n)) : waitVol I d S 1 = 0 := by
  exact occupation_one I d _ _

@[simp] theorem reach_one (i : Fin n) (S : Finset (Fin n)) : reachVol I d i S 1 = 0 := by
  exact occupation_one I d _ _

/-- Keeping a label pending increases the thresholds for all its rivals. -/
theorem reachVol_ge_erase_wait (hd : 0 ≤ d) {i : Fin n} (hi : i ∈ S) (ht : t ≤ 1) :
    waitVol I d (S.erase i) t ≤ reachVol I d i S t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    refine backward ht (cont_wait I d hd _) (cont_reach I d hd _ _)
      (fun u _ ↦ wait_deriv I d hd _ u) (fun u _ ↦ reach_deriv I d hd hi u)
      (by simp) fun u hu ↦ ?_
    rw [neg_le_neg_iff, card_erase_of_mem hi]
    refine add_le_add le_rfl (sum_le_sum fun j hj ↦ ?_)
    obtain ⟨hji, hjs⟩ := mem_erase.mp hj
    rw [erase_right_comm]
    exact mul_le_mul (prob_mono I d (erase_subset i S) j hu.2.le)
      (ih _ (erase_ssubset hjs) (mem_erase.mpr ⟨hji.symm, hi⟩) hu.2.le)
      (wait_nn I d _ hu.2.le) (prob_mem I d _ _ _).1

/-- Under the optimal waiting rule the probability of reaching any one label
dominates the mean fraction of the interval spent waiting. -/
theorem waitVol_le_time_mul_reachVol (hd : 0 ≤ d) {i : Fin n} (hi : i ∈ S) (ht : t ≤ 1) :
    waitVol I d S t ≤ (1-t) * reachVol I d i S t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    refine backward ht (cont_wait I d hd _)
      ((continuous_const.sub continuous_id').mul (cont_reach I d hd i S))
      (fun u _ ↦ wait_deriv I d hd _ u) (fun u _ ↦
        ((hasDerivAt_id' u).const_sub (1 : ℝ)).hasDerivWithinAt.mul (reach_deriv I d hd hi u))
      (by simp) fun u hu ↦ ?_
    have hx := (mul_le_of_le_one_left (wait_nn I d (S.erase i) hu.2.le)
      (prob_mem I d S i u).2).trans (reachVol_ge_erase_wait I d hd hi hu.2.le)
    have hs : (∑ j ∈ S.erase i, prob I d S j u * waitVol I d (S.erase j) u) ≤
        (1-u) * ∑ j ∈ S.erase i, prob I d S j u * reachVol I d i (S.erase j) u := by
      rw [mul_sum]
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨hji, hjs⟩ := mem_erase.mp hj
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (ih _ (erase_ssubset hjs) (mem_erase.mpr ⟨hji.symm, hi⟩) hu.2.le)
        (prob_mem I d _ _ _).1
    have hc : (1-u) * (1-u)^(S.card-1) = (1-u)^S.card := by
      rw [← pow_succ', Nat.sub_add_cancel (card_pos.mpr ⟨i, hi⟩)]
    rw [← add_sum_erase S _ hi]
    linarith only [hx, hs, hc]

end ProphetSeparation.Wait
