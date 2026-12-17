module

public import ProphetSeparation.Waiting.Exchange
public import ProphetSeparation.Window.High
public import ProphetSeparation.Window.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Capping a tight finite instance

`toWait` transfers a hypothetical counterexample to the waiting game.
The denominator after capping may increase when several offers exceed the cap.
We normalize by this new denominator only after proving the bonus comparison.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date

/-- Contradiction hypothesis for a finite instance at margin `ε`, in prophet units. -/
structure TightAt (I : Instance n) (ε : ℝ) : Prop where
  norm : prophet I = 1
  close : online I ≤ c_first + ε

/-- Contradiction hypothesis after capping and rescaling. All five properties
are consequences of the finite hypothesis by `toWait`. The rate `d` is the
payment per unit time while still active, including time up to expiry. -/
structure WaitTight (I : Instance n) (d ε : ℝ) : Prop where
  norm : prophet I + d = 1
  drift : 0.277 ≤ d
  cap : ∀ i x, x ∈ (I i).support → x ≤ 0.723
  close : val I d univ 1 ≤ c_first + ε
  barrier : val I d univ 1 < 0.7223

/-- Cap every offer at the original full-information value. -/
def capPrices : Prices I :=
  ⟨fun _ x ↦ min x (online I), fun i x hx ↦
    le_min ((I i).value_nonneg x hx) (online_nonneg I)⟩

/-- The mean amount discarded by capping the specified offer. -/
def bonus (i : Fin n) := (I i).mean (Window.surplus (online I))

variable {ε : ℝ}


theorem bonus_nn (i : Fin n) : 0 ≤ bonus I i := by
  exact mean_nn _ fun x _ ↦ Window.surplus_nn _ _

/-- Capping changes the first-arrival expectation by exactly the reach bonus
at the ordinary continuation price. -/
theorem bonus_eq (S : Finset (Fin n)) (i : Fin n) :
    ((capPrices I).table i).mean (fun x ↦ max x (Clock.value I (S.erase i))) +
      bonus I i = Clock.branch I S i := by
  rw [Prices.mean, bonus, ← Window.mean_add]
  refine congrArg (I i).mean (funext fun x ↦ ?_)
  change max (min x (online I)) (Clock.value I (S.erase i)) + max (x-online I) 0 =
    max x (Clock.value I (S.erase i))
  rcases le_total x (online I) with hx | hx
  · rw [min_eq_left hx, max_eq_right (sub_nonpos.mpr hx), add_zero]
  have h := Window.value_le I (S.erase i)
  rw [min_eq_right hx, max_eq_left h, max_eq_left (sub_nonneg.mpr hx),
    max_eq_left (h.trans hx)]
  ring

/-- The original Bellman function exactly accounts for the capped game with bonuses. -/
theorem cap_bound : BonusBound (capPrices I).table (bonus I) (Clock.value I) := by
  refine ⟨Window.value_nn _ _, fun S ↦ ?_⟩
  simp only [bonus_eq, Clock.branch_sum, le_refl]

theorem cap_wait_le :
    val (capPrices I).table (∑ i, bonus I i) univ 1 ≤ online I := by
  rw [← Window.value_univ]
  exact wait_le_bonus _ _ _ (sum_nonneg fun i _ ↦ bonus_nn I i)
    (bonus_nn I) (cap_bound I) _ zero_lt_one (by rw [mul_one])

/-- Discarded winner revenue cannot exceed the total reach bonuses. -/
theorem benchmark_le_cap_add (hn : 0 < n) :
    prophet I ≤ prophet (capPrices I).table + ∑ i, bonus I i := by
  obtain ⟨w, hw⟩ := Window.ranked_exists hn
  refine le_trans ?_ (add_le_add_left ((capPrices I).benchmark w) _)
  rw [← Window.ranked_optimal I hw, Window.amount, score, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [bonus, ← Window.mean_add]
  refine mean_mono _ fun x _ ↦ ?_
  have hw' := choiceProb_mem I w i x
  have he := mul_le_of_le_one_left (Window.surplus_nn (online I) x) hw'.2
  change choiceProb I w i x * x ≤
    choiceProb I w i x * min x (online I) + Window.surplus (online I) x
  have hx : x = min x (online I) + Window.surplus (online I) x := by
    unfold Window.surplus
    rcases le_total x (online I) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring
  calc
    _ = choiceProb I w i x * (min x (online I) + Window.surplus (online I) x) :=
      congrArg (_ * ·) hx
    _ ≤ _ := by rw [mul_add]; exact add_le_add_right he _

theorem prophet_le_cap (hn : 0 < n) : prophet (capPrices I).table ≤ online I := by
  let J := (capPrices I).table
  obtain ⟨w, hw⟩ := Window.ranked_exists hn
  have ht : Window.amount J (fun i x ↦ choiceProb J w i x * online I) = online I := by
    unfold Window.amount
    simp only [Window.mean_mul_right, ← sum_mul, choice_total, one_mul]
  rw [← Window.ranked_optimal J hw]
  refine le_trans ?_ ht.le
  refine Window.amount_mono J fun i x hx ↦ mul_le_mul_of_nonneg_left ?_
    (choiceProb_mem J w i x).1
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx
  exact min_le_right _ _

/-- Normalize the capped game. Its drift and support bounds are derived here. -/
theorem toWait (hn : 0 < n) (hε : ε ≤ 1 / 10^11) (h : TightAt I ε) :
    ∃ (J : Instance n) (r : ℝ), WaitTight J r ε := by
  let J := (capPrices I).table
  let b := ∑ i, bonus I i
  let D := prophet J + b
  have hD : 1 ≤ D := h.norm ▸ benchmark_le_cap_add I hn
  have hp : 0 < D := zero_lt_one.trans_le hD
  have hr := inv_nonneg.mpr hp.le
  have hm : D⁻¹ * online I ≤ online I :=
    mul_le_of_le_one_left (online_nonneg I) (inv_le_one_of_one_le₀ hD)
  have hu : online I < 0.7223 := by linarith only [c_first_bound, h.close, hε]
  have hc : val (Window.scale J D⁻¹ hr).table (D⁻¹*b) univ 1 ≤ online I := by
    rw [val_scale]
    exact (mul_le_mul_of_nonneg_left (cap_wait_le I) hr).trans hm
  have he : D⁻¹ * prophet J + D⁻¹*b = 1 := by
    rw [← mul_add]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨(Window.scale J D⁻¹ hr).table, D⁻¹*b, ?_, ?_, ?_, hc.trans h.close, hc.trans_lt hu⟩
  · rw [Window.prophet_scale]
    exact he
  · have hx := (mul_le_mul_of_nonneg_left (prophet_le_cap I hn) hr).trans hm
    change D⁻¹ * prophet J ≤ online I at hx
    linarith only [hu, he, hx]
  · intro i x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hy
    change D⁻¹ * min z (online I) ≤ 0.723
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hr).trans
      (hm.trans (by linarith only [hu]))

end ProphetSeparation.Wait
