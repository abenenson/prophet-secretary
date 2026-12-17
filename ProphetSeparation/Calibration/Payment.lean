module

public import ProphetSeparation.Calibration.Telescope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From rank prices to a bound for the weighted residual

The overhead is common to every rank. Including the zero-value ties
in priority makes total rank length one, so the overhead is paid once.
The comparison uses the actual terminal survival of each atom.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Clock Finset intervalIntegral

/-- The total payment from a constant-mass comparison with endpoint survival r. -/
def Drift.payment (D : Drift) (C : ℝ → ℝ) (p r w : ℝ) :=
  p * ∫ z in (0 : ℝ)..1, C z * max (w - D.run p (D.start p r w) z) 0

/-- Increment inequality on every subinterval of the label probability coordinate. -/
def Pays (D : Drift) (C K : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ r ∈ Ioc (0 : ℝ) 1, ∀ w ∈ Ioc (0 : ℝ) 1, ∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 →
    7 / 25 ≤ D.start q r w →
    D.payment C q r w - D.payment C p r w + c * ((q - p) * w) ≤
      K ((1 - p) * w) - K ((1 - q) * w)

variable {n : ℕ} {I : Instance n} {hn : 0 < n}
    (s : Schedule I (priority hn) (720 / 1000)) {C K : ℝ → ℝ} {c : ℝ}

theorem Drift.payment_zero (D : Drift) (C : ℝ → ℝ) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    D.payment C p r 0 = 0 := by
  have ha := D.start_pos hp hr (le_refl 0)
  have he : (∫ z in (0 : ℝ)..1, C z * max (0 - D.run p (D.start p r 0) z) 0) =
      ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    apply integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro z hz
    have ht := (D.run_zero p _).symm.trans_le ((D.run_strict hp ha).monotone hz.1)
    dsimp only
    rw [max_eq_right (sub_nonpos.mpr ht), mul_zero]
  rw [payment, he]
  simp

theorem Pays.incl_zero {D : Drift} (h : Pays D C K c)
    {r w p q : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (ha : 7 / 25 ≤ D.start q r w) :
    D.payment C q r w - D.payment C p r w + c * ((q - p) * w) ≤
      K ((1 - p) * w) - K ((1 - q) * w) := by
  rcases hw.1.eq_or_lt with he | he
  · subst w
    simp [D.payment_zero C hp hr.1, D.payment_zero C (hp.trans hpq) hr.1]
  exact h r hr w ⟨he, hw.2⟩ p q hp hpq hq ha

theorem boosted_cont {i : Fin n} {p t : ℝ} (h : Prior s i p t) :
    Continuous (boosted s i p t) :=
  (continuous_const.sub ((actual s).run_cont h.mass h.pos)).max continuous_const

theorem increment_cont {i : Fin n} {v : ℝ} (hv : v ∈ atoms (I i)) :
    Continuous (incrementAt s i v) :=
  (continuous_const.mul (boosted_cont s (active_prior s i hv))).sub
    (continuous_const.mul (boosted_cont s (ahead_prior s i hv)))

theorem price_atom (hc : Continuous C) (h : Pays (actual s) C K c)
    (i : Fin n) {v : ℝ} (hv : v ∈ atoms (I i)) :
    (∫ z in (0 : ℝ)..1, C z * incrementAt s i v z) +
      c * ((I i).mass v * choiceProb I (priority hn) i v) ≤
        K (enter I i v) - K (leave I i v) := by
  let p := ahead (I i) v
  let q := p + (I i).mass v
  let t := exitAt s i v
  have hp := ahead_prior s i hv
  have hq := active_prior s i hv
  have he := h.incl_zero ⟨alive_pos s i t, alive_le_one s i t⟩
    (show own s i t ∈ Icc (0 : ℝ) 1 by
      rw [show own s i t = _ from exit_own s i v]
      exact choiceProb_mem I (priority hn) i v)
    hp.mass (le_add_of_nonneg_right (atom_pos hv).le) (ahead_add_le hv) hq.seed_floor
  have hh : (fun z ↦ C z * incrementAt s i v z) = fun z ↦
      q * (C z * boosted s i q t z) - p * (C z * boosted s i p t z) := by
    ext z
    change C z * (q * boosted s i q t z - p * boosted s i p t z) = _
    ring
  rw [hh, integral_sub (f := fun z ↦ q * (C z * boosted s i q t z))
    (g := fun z ↦ p * (C z * boosted s i p t z))
    (((hc.mul (boosted_cont s hq)).intervalIntegrable _ _).const_mul _)
    (((hc.mul (boosted_cont s hp)).intervalIntegrable _ _).const_mul _),
    integral_const_mul, integral_const_mul, enter_eq hn hv, leave_eq hn hv, ← exit_own s i v]
  rw [add_sub_cancel_left] at he
  exact he

private theorem integrable_label (hc : Continuous C) (i : Fin n) :
    IntervalIntegrable (fun z ↦ ∑ v ∈ atoms (I i), C z * incrementAt s i v z)
      MeasureTheory.volume 0 1 :=
  (continuous_finsetSum _ fun _ hv ↦ hc.mul (increment_cont s hv)).intervalIntegrable _ _

theorem price_label (hc : Continuous C) (h : Pays (actual s) C K c) (i : Fin n) :
    (∫ z in (0 : ℝ)..1, ∑ v ∈ atoms (I i), C z * incrementAt s i v z) +
      c * (I i).mean (choiceProb I (priority hn) i) ≤
        ∑ v ∈ atoms (I i), (K (enter I i v) - K (leave I i v)) := by
  rw [integral_finsetSum (f := fun v z ↦ C z * incrementAt s i v z)
    (fun _ hv ↦ (hc.mul (increment_cont s hv)).intervalIntegrable _ _),
    atom_mean, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ hv ↦ price_atom s hc h i hv

theorem residual_cont {w : Selector n} (S : Schedule I w (720 / 1000)) :
    ContinuousOn (residual S) (Ici 0) := by
  have he : residual S = fun z ↦ 1 - S.paid (timeAt S z) / (720 / 1000) :=
    funext (residual_eq S)
  rw [he]
  exact continuousOn_const.sub
    ((S.paid_continuous.comp_continuousOn (timeAt_cont S)).div_const _)

/-- One primitive, shared by all labels, pays for the weighted residual. -/
theorem weighted_residual_le (hc : Continuous C) (hc' : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ C x)
    (hK : MonotoneOn K (Icc 0 1)) (h : Pays (actual s) C K c) :
    (∫ z in (0 : ℝ)..1, C z * residual s z) + c ≤ K 1 - K 0 := by
  let f (i : Fin n) (z : ℝ) := ∑ v ∈ atoms (I i), C z * incrementAt s i v z
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : IntervalIntegrable (f i) MeasureTheory.volume 0 1 :=
    integrable_label s hc i
  have hm : (∫ z in (0 : ℝ)..1, C z * residual s z) ≤
      ∫ z in (0 : ℝ)..1, ∑ i, f i z := by
    have hr := ((hc.continuousOn (s := Icc 0 1)).mul ((residual_cont s).mono Icc_subset_Ici_self))
    refine integral_mono_on zero_le_one (hr.intervalIntegrable_of_Icc zero_le_one)
      (by simpa only [← Finset.sum_apply] using IntervalIntegrable.sum _ hi) ?_
    intro z hz
    have he := mul_le_mul_of_nonneg_left (residual_le_increments s hz.1) (hc' z hz)
    simpa only [mul_sum, f] using he
  refine le_trans (add_le_add_left hm c) (le_trans ?_ (rank_sum I hn hK))
  have he : c = ∑ i, c * (I i).mean (choiceProb I (priority hn) i) := by
    rw [← mul_sum, choice_total, mul_one]
  rw [integral_finsetSum hi, he, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ price_label s hc h i

end ProphetSeparation.Calibration
