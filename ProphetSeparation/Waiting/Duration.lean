module

public import ProphetSeparation.Waiting.Basic
public import ProphetSeparation.Window.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Changing duration, rate and units

`net_bounds` compares the net values at two total rewards for waiting to
expiry. It gives monotonicity of the full value and the reverse monotonicity
of the net value. `val_scale` changes the units of both prizes and time payments.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


/-- Expected net return on seeing identity `i` with `h` units left. -/
def branch (S : Finset (Fin n)) (i : Fin n) (h : ℝ) :=
  (I i).mean fun x ↦ max (x - d * h) (net I d (S.erase i) h)


theorem cont_branch (S : Finset (Fin n)) (i : Fin n) : Continuous (branch I d S i) := by
  unfold branch Law.mean
  have hc := cont_net I d (S.erase i)
  fun_prop

/-- Condition on the first arrival and integrate its remaining fraction. -/
theorem net_rec (S : Finset (Fin n)) (h : ℝ) :
    net I d S h = ∑ i ∈ S, ∫ z in (0 : ℝ)..1,
      z ^ (S.card - 1) * branch I d S i (h*z) := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs.card_pos.ne'
  rw [net, hk, netAux, Nat.succ_sub_one]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [branch, net, card_erase_of_mem hi, hk, Nat.succ_sub_one, mul_assoc]

theorem cont_integrand (S : Finset (Fin n)) (i : Fin n) (h : ℝ) :
    Continuous fun z ↦ z ^ (S.card - 1) * branch I d S i (h*z) := by
  have hc := cont_branch I d S i
  fun_prop

/-- The difference of net values lies between zero and the change in expiry payoff. -/
theorem net_bounds (e : ℝ) (S : Finset (Fin n)) {h u : ℝ} (hle : d*h ≤ e*u) :
    net I e S u ≤ net I d S h ∧ net I d S h ≤ net I e S u + (e*u - d*h) := by
  induction S using Finset.strongInductionOn generalizing h u with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [hle]
    let δ := e*u - d*h
    have aux (i) (hi : i ∈ S) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
        branch I e S i (u*z) ≤ branch I d S i (h*z) ∧
        branch I d S i (h*z) ≤ branch I e S i (u*z) + δ := by
      have hz' : d*(h*z) ≤ e*(u*z) := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hle hz.1
      have hδ : e*(u*z) - d*(h*z) ≤ δ := by
        rw [← mul_assoc, ← mul_assoc, ← sub_mul]
        exact mul_le_of_le_one_right (sub_nonneg.mpr hle) hz.2
      obtain ⟨hm, hb⟩ := ih _ (erase_ssubset hi) hz'
      constructor
      · exact Date.mean_mono _ fun _ _ ↦ max_le_max (sub_le_sub_left hz' _) hm
      unfold branch
      conv_rhs => rhs; rw [← Date.mean_const (I i) δ]
      rw [← Window.mean_add]
      refine Date.mean_mono _ fun x _ ↦ ?_
      rw [← max_add_add_right]
      exact max_le_max (by linarith only [hδ]) (hb.trans (add_le_add_right hδ _))
    rw [net_rec, net_rec]
    constructor
    · refine sum_le_sum fun i hi ↦ intervalIntegral.integral_mono_on zero_le_one
        ((cont_integrand I e S i u).intervalIntegrable _ _)
        ((cont_integrand I d S i h).intervalIntegrable _ _) fun z hz ↦ ?_
      exact mul_le_mul_of_nonneg_left (aux i hi z hz).1 (pow_nonneg hz.1 _)
    have he : δ = ∑ _i ∈ S, ∫ z in (0 : ℝ)..1, z ^ (S.card - 1) * δ := by
      rw [sum_const, nsmul_eq_mul, integral_const_branch,
        ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel hs.card_pos,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs.card_pos.ne')]
    rw [show e*u - d*h = δ from rfl, he, ← sum_add_distrib]
    refine sum_le_sum fun i hi ↦ ?_
    have h₁ := (cont_integrand I e S i u).intervalIntegrable (μ := volume) 0 1
    have h₂ : Continuous (fun z : ℝ ↦ z ^ (S.card-1) * δ) := by fun_prop
    rw [← intervalIntegral.integral_add h₁ (h₂.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((cont_integrand I d S i h).intervalIntegrable _ _)
      (h₁.add (h₂.intervalIntegrable _ _)) fun z hz ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (aux i hi z hz).2 (pow_nonneg hz.1 _)

theorem net_anti_time (hd : 0 ≤ d) (S : Finset (Fin n)) : Antitone (net I d S) := by
  exact fun _ _ h ↦ (net_bounds I d d S (mul_le_mul_of_nonneg_left h hd)).1

theorem val_mono_time (hd : 0 ≤ d) (S : Finset (Fin n)) : Monotone (val I d S) := by
  intro h u hu
  unfold val
  linarith only [(net_bounds I d d S (mul_le_mul_of_nonneg_left hu hd)).2]

/-- Stretching the interval and changing the waiting rate are equivalent
when the total payment for waiting to expiry stays fixed. -/
theorem val_eq_of_mul_eq (e : ℝ) (S : Finset (Fin n)) {h u : ℝ} (he : d*h = e*u) :
    val I d S h = val I e S u := by
  obtain ⟨hl, hr⟩ := net_bounds I d e S he.le
  unfold val
  linarith only [he, hl, hr]

theorem net_nn (S : Finset (Fin n)) (h : ℝ) : 0 ≤ net I d S h := by
  induction S using Finset.strongInductionOn generalizing h with
  | _ S ih =>
    rw [net_rec]
    refine sum_nonneg fun i hi ↦ intervalIntegral.integral_nonneg zero_le_one fun z hz ↦
      mul_nonneg (pow_nonneg hz.1 _) (Date.mean_nn _ fun x _ ↦ ?_)
    exact (ih _ (erase_ssubset hi) _).trans (le_max_right _ _)

theorem val_ge (S : Finset (Fin n)) (h : ℝ) : d*h ≤ val I d S h := by
  exact le_add_of_nonneg_left (net_nn I d S h)

/-- Scaling both the offers and the waiting rate scales the value. -/
theorem net_scale (r : ℝ) (hr : 0 ≤ r) (S : Finset (Fin n)) (h : ℝ) :
    net (Window.scale I r hr).table (r*d) S h = r * net I d S h := by
  induction S using Finset.strongInductionOn generalizing h with
  | _ S ih =>
    rw [net_rec, net_rec, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [mul_left_comm r, branch, branch, Date.Prices.mean, ← Window.mean_mul _ r]
    refine congrArg (_ * ·) (congrArg (I i).mean (funext fun x ↦ ?_))
    rw [ih _ (erase_ssubset hi), mul_max_of_nonneg _ _ hr, mul_sub, mul_assoc]
    rfl

/-- Homogeneity of the full waiting game, including the expiry payment. -/
theorem val_scale (r : ℝ) (hr : 0 ≤ r) (S : Finset (Fin n)) (h : ℝ) :
    val (Window.scale I r hr).table (r*d) S h = r * val I d S h := by
  rw [val, val, net_scale, mul_add, mul_assoc]

end ProphetSeparation.Wait
