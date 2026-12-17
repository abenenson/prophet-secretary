module

public import ProphetSeparation.Waiting.Duration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# First-arrival identities for the scaled kernel

The volume factor cancels the change of variables to remaining duration.
`scaledNet_deriv` is used to compare subsets and `scaledVal_deriv` to price
the live states of a date rule.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


/-- Net value times the volume of the possible remaining dates. -/
def scaledNet (S : Finset (Fin n)) (h : ℝ) := h ^ S.card * net I d S h

/-- Branch in full rewards, before subtracting the payment at expiry. -/
def full (S : Finset (Fin n)) (i : Fin n) (h : ℝ) :=
  (I i).mean fun x ↦ max x (val I d (S.erase i) h)


theorem scaledNet_zero (S : Finset (Fin n)) : scaledNet I d S 0 = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [scaledNet]
  · simp [scaledNet, zero_pow hs.card_pos.ne']

theorem scaledVal_zero (S : Finset (Fin n)) : scaledVal I d S 0 = 0 := by
  simpa only [scaledVal, scaledNet, val, mul_zero, add_zero] using scaledNet_zero I d S

theorem cont_scaledNet (S : Finset (Fin n)) : Continuous (scaledNet I d S) := by
  exact (continuous_id'.pow _).mul (cont_net I d S)

theorem cont_scaledVal (S : Finset (Fin n)) : Continuous (scaledVal I d S) := by
  exact (continuous_id'.pow _).mul (cont_val I d S)

theorem scaledNet_eq (S : Finset (Fin n)) :
    scaledNet I d S = fun h ↦ ∑ i ∈ S, ∫ u in (0 : ℝ)..h,
      u ^ (S.card-1) * branch I d S i u := by
  funext h
  rw [scaledNet, net_rec, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hc : 0 < S.card := card_pos.mpr ⟨i, hi⟩
  have e := intervalIntegral.smul_integral_comp_mul_left
    (fun u ↦ u ^ (S.card - 1) * branch I d S i u) h (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at e
  rw [← e, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [mul_pow, ← mul_assoc h, ← mul_assoc h, ← pow_succ', Nat.sub_add_cancel hc]
  ring

/-- First-arrival formula in net rewards, valid also at zero. -/
theorem scaledNet_deriv (S : Finset (Fin n)) (h : ℝ) :
    HasDerivAt (scaledNet I d S)
      (∑ i ∈ S, h ^ (S.card - 1) * branch I d S i h) h := by
  rw [scaledNet_eq]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hc : Continuous fun u ↦ u ^ (S.card-1) * branch I d S i u :=
    (continuous_id'.pow _).mul (cont_branch I d S i)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 h)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem branch_eq (S : Finset (Fin n)) (i : Fin n) :
    branch I d S i = fun u ↦ full I d S i u - d*u := by
  funext u
  unfold branch full val
  conv_rhs => rhs; rw [← Date.mean_const (I i) (d*u)]
  rw [← Window.mean_sub]
  refine congrArg (I i).mean (funext fun x ↦ ?_)
  rw [← max_sub_sub_right, add_sub_cancel_right]

/-- First-arrival formula including the payment while waiting. -/
theorem scaledVal_deriv (S : Finset (Fin n)) (h : ℝ) :
    HasDerivAt (scaledVal I d S)
      (d * h ^ S.card + ∑ i ∈ S, h ^ (S.card-1) * full I d S i h) h := by
  have he : scaledVal I d S = fun u ↦ scaledNet I d S u + d * u ^ (S.card + 1) := by
    funext u
    rw [scaledVal, val, scaledNet, pow_succ]
    ring
  rw [he]
  convert (scaledNet_deriv I d S h).add ((hasDerivAt_pow (S.card+1) h).const_mul d)
    using 1
  simp only [branch_eq I d, mul_sub, sum_sub_distrib, sum_const, nsmul_eq_mul,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  have hp : h ^ (S.card-1) * h = h ^ S.card := by
    rw [← pow_succ, Nat.sub_add_cancel hs.card_pos]
  linear_combination (S.card : ℝ) * d * hp

/-- Calendar-time derivative used for the live-subset aggregate. -/
theorem calendar_deriv (S : Finset (Fin n)) (t : ℝ) :
    HasDerivWithinAt (fun s ↦ scaledVal I d S (1-s))
      (-(d * (1-t)^S.card + ∑ i ∈ S, (1-t)^(S.card-1) * full I d S i (1-t)))
      (Ici t) t := by
  simpa only [mul_neg, mul_one, Function.comp_def] using
    ((scaledVal_deriv I d S (1-t)).comp t ((hasDerivAt_id' t).const_sub (1 : ℝ))).hasDerivWithinAt

end ProphetSeparation.Wait
