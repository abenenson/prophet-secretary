module

public import ProphetSeparation.FixedPoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Conservation of selection probability

The product of the survivals is the probability no arrival has triggered yet.
Its increase in remaining time is exactly the cumulative probability credited
to the individual types. The preliminary bound `classical_bound` illustrates how a time
estimate transfers to the finite-support game.
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace Clock

open Finset Set

variable {n : ℕ} {I : Instance n} {w : Selector n} {c : ℝ}

/-- A solution of the simultaneous clock equations before imposing the unit time limit. -/
structure Schedule (I : Instance n) (w : Selector n) (c : ℝ) where
  x : Fin n → ℝ → ℝ
  T : ℝ
  T_nonneg : 0 ≤ T
  duration : ∀ i v, x i v ∈ Set.Icc 0 T
  exactArea : ∀ i v, area I x i (x i v) = c * choiceProb I w i v
  lower : ∀ i t, 0 ≤ t → 1 - c ≤ survival I x i t
  scale : c ∈ Set.Ico 0 1

theorem schedule_nonempty (I : Instance n) (w : Selector n) (hc : c ∈ Set.Ico 0 1) :
    Nonempty (Schedule I w c) := by
  obtain ⟨T, x, hT, hx, he, hl⟩ := windows_exist I w hc
  exact ⟨⟨x, T, hT, hx, he, hl, hc⟩⟩

namespace Schedule

variable (s : Schedule I w c)

/-- Probability that no identity has triggered. -/
def live (t : ℝ) : ℝ := ∏ i, survival I s.x i t

/-- Total activation probability attributed to one identity on `[0,t]`. -/
def share (i : Fin n) (t : ℝ) : ℝ :=
  (I i).mean fun v ↦ area I s.x i (min t (s.x i v))

/-- Total activation probability on `[0,t]`. -/
def paid (t : ℝ) : ℝ := ∑ i, s.share i t

theorem live_continuous : Continuous s.live := by
  exact continuous_finsetProd _ fun i _ ↦ survival_continuous I s.x i

theorem paid_continuous : Continuous s.paid := by
  unfold paid share Law.mean
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun v _ ↦ ?_
  exact continuous_const.mul (partialArea_continuous (others_continuous I s.x i) (s.x i v))

theorem live_deriv (t : ℝ) :
    HasDerivWithinAt s.live (∑ i, others I s.x i t * rate I s.x i t) (Ici t) t := by
  unfold live others
  simpa only [smul_eq_mul] using HasDerivWithinAt.fun_finsetProd (u := Finset.univ)
    (fun i _ ↦ survival_deriv I s.x i t)

theorem paid_deriv (t : ℝ) :
    HasDerivWithinAt s.paid (∑ i, others I s.x i t * rate I s.x i t) (Ici t) t := by
  unfold paid share
  refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
  have he : others I s.x i t * rate I s.x i t =
      (I i).mean (fun v ↦ if t < s.x i v then others I s.x i t else 0) := by
    unfold rate Law.mean
    rw [Finset.mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hv : t < s.x i v <;> simp [hv, mul_comm]
  rw [he]
  exact (I i).right_deriv (f := fun v ↦ partialArea (others I s.x i) (s.x i v))
    fun _ _ ↦ partialArea_deriv (others_continuous I s.x i) _ _

theorem live_end : s.live s.T = 1 := by
  exact prod_eq_one fun i _ ↦ survival_end I s.x (fun j v ↦ (s.duration j v).2) i

theorem paid_end : s.paid s.T = c := by
  have hm (i : Fin n) (v : ℝ) : min s.T (s.x i v) = s.x i v :=
    min_eq_right (s.duration i v).2
  calc
    _ = c * ∑ i, (I i).mean (choiceProb I w i) := by
      simp only [paid, share, hm, s.exactArea, Law.mean, Finset.mul_sum, mul_left_comm]
    _ = c := by rw [choice_total, mul_one]

theorem paid_zero : s.paid 0 = 0 := by
  have hm (i : Fin n) (v : ℝ) : min 0 (s.x i v) = 0 := min_eq_left (s.duration i v).1
  simp [paid, share, hm, area, Law.mean]

/-- Exact probability balance, including all switch times. -/
theorem balance {t : ℝ} (ht : 0 ≤ t) : s.live t = 1 - c + s.paid t := by
  have h (b : ℝ) (hb : 0 ≤ b) : s.live b = s.live 0 + s.paid b := by
    have hl := s.live_continuous.continuousOn (s := Set.Icc 0 b)
    have hr := ((continuous_const (y := s.live 0)).add s.paid_continuous).continuousOn
      (s := Set.Icc 0 b)
    apply le_antisymm
    · exact image_le_of_deriv_right_le_deriv_boundary hl (fun u _ ↦ s.live_deriv u)
        (by simp [s.paid_zero]) hr (fun u _ ↦ (s.paid_deriv u).const_add _)
        (fun _ _ ↦ le_rfl) ⟨hb, le_rfl⟩
    · exact image_le_of_deriv_right_le_deriv_boundary hr
        (fun u _ ↦ (s.paid_deriv u).const_add _) (by simp [s.paid_zero]) hl
        (fun u _ ↦ s.live_deriv u) (fun _ _ ↦ le_rfl) ⟨hb, le_rfl⟩
  have he := h s.T s.T_nonneg
  rw [s.live_end, s.paid_end] at he
  rw [h t ht, he, add_sub_cancel_right]


/-- Unnormalized residual clock. At the target horizon this equals the scale `c`. -/
def clock (t : ℝ) : ℝ := ∫ u in 0..t, s.live u

theorem survival_pos (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : 0 < survival I s.x i t := by
  exact (sub_pos.mpr s.scale.2).trans_le (s.lower i t ht)

theorem live_mono : MonotoneOn s.live (Set.Ici 0) := by
  intro t ht u _ htu
  exact prod_le_prod₀ (fun i _ ↦ (s.survival_pos i ht).le)
    (fun i _ ↦ survival_mono I s.x i htu)

theorem live_lower {t : ℝ} (ht : 0 ≤ t) : 1 - c ≤ s.live t := by
  have h0 := s.balance (t := 0) le_rfl
  rw [s.paid_zero, add_zero] at h0
  exact h0.ge.trans (s.live_mono le_rfl ht ht)

theorem live_pos {t : ℝ} (ht : 0 ≤ t) : 0 < s.live t := by
  exact (sub_pos.mpr s.scale.2).trans_le (s.live_lower ht)

theorem live_le_one {t : ℝ} (ht : 0 ≤ t) : s.live t ≤ 1 := by
  exact prod_le_one₀ (fun i _ ↦ (s.survival_pos i ht).le)
    (fun i _ ↦ survival_le_one I s.x i t)

theorem live_eq (i : Fin n) (t : ℝ) :
    s.live t = survival I s.x i t * others I s.x i t := by
  exact (mul_prod_erase _ _ (mem_univ i)).symm

theorem others_pos (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : 0 < others I s.x i t := by
  exact prod_pos fun j _ ↦ s.survival_pos j ht

theorem live_le_others (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : s.live t ≤ others I s.x i t := by
  rw [s.live_eq i]
  exact mul_le_of_le_one_left (s.others_pos i ht).le (survival_le_one I s.x i t)

theorem clock_deriv (t : ℝ) : HasDerivAt s.clock (s.live t) t := by
  exact intervalIntegral.integral_hasDerivAt_right (s.live_continuous.intervalIntegrable 0 t)
    s.live_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter s.live_continuous.continuousAt

theorem clock_le_area (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    s.clock t ≤ area I s.x i t := by
  exact intervalIntegral.integral_mono_on ht (s.live_continuous.intervalIntegrable 0 t)
    ((others_continuous I s.x i).intervalIntegrable 0 t) fun _ hu ↦ s.live_le_others i hu.1

theorem clock_lower {t : ℝ} (ht : 0 ≤ t) : t * (1 - c) ≤ s.clock t := by
  calc
    _ = ∫ _u in (0 : ℝ)..t, 1 - c := by simp [intervalIntegral.integral_const, mul_sub]
    _ ≤ _ := intervalIntegral.integral_mono_on ht intervalIntegrable_const
      (s.live_continuous.intervalIntegrable 0 t) fun _ hu ↦ s.live_lower hu.1

theorem clock_strict : StrictMonoOn s.clock (Set.Ici 0) := by
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (fun t _ ↦ (s.clock_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (s.clock_deriv t).hasDerivWithinAt)
    (fun _ ht ↦ s.live_pos (interior_subset ht))

theorem area_strict (i : Fin n) : StrictMonoOn (area I s.x i) (Set.Ici 0) := by
  have hf := others_continuous I s.x i
  have hd (t : ℝ) : HasDerivAt (area I s.x i) (others I s.x i t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).hasDerivWithinAt)
    (fun _ ht ↦ s.others_pos i (interior_subset ht))

/-- Each activation window fits as soon as the residual clock reaches its target. -/
theorem duration_le {t : ℝ} (ht : 0 ≤ t) (h : c ≤ s.clock t) (i : Fin n) (v : ℝ) :
    s.x i v ≤ t := by
  apply ((s.area_strict i).le_iff_le (s.duration i v).1 ht).mp
  rw [s.exactArea]
  exact (mul_le_of_le_one_right s.scale.1 (choiceProb_mem I w i v).2).trans
    (h.trans (s.clock_le_area i ht))

/-- A numerical or analytic time certificate suffices for the benchmark comparison. -/
theorem sound (h : c ≤ s.clock 1) :
    c * ∑ i, (I i).mean (fun v ↦ choiceProb I w i v * v) ≤ online I := by
  exact online_of_windows I s.x w
    (fun i v ↦ ⟨(s.duration i v).1, s.duration_le zero_le_one h i v⟩) s.exactArea

end Schedule

namespace Schedule

variable (s : Schedule I w c)

theorem clock_zero : s.clock 0 = 0 := by
  simp [clock]

theorem clock_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s.clock t := by
  exact (mul_nonneg ht (sub_nonneg.mpr s.scale.2.le)).trans (s.clock_lower ht)

/-- Credited probability is at least the integral of full survival,
in unnormalized coordinates. This is the elementary estimate at every knot. -/
theorem clock_le_paid {t : ℝ} (ht : 0 ≤ t) (hu : s.clock t ≤ c) :
    s.clock t ≤ s.paid t := by
  calc
    _ = s.clock t * ∑ i, (I i).mean (choiceProb I w i) := by rw [choice_total, mul_one]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      unfold share Law.mean
      rw [Finset.mul_sum]
      refine sum_le_sum fun v hv ↦ ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ ((I i).mass_nonneg v hv)
      have hp := choiceProb_mem I w i v
      change s.clock t * choiceProb I w i v ≤ area I s.x i (min t (s.x i v))
      rcases le_total t (s.x i v) with h | h
      · rw [min_eq_left h]
        exact (mul_le_of_le_one_right (s.clock_nonneg ht) hp.2).trans (s.clock_le_area i ht)
      · rw [min_eq_right h, s.exactArea]
        exact mul_le_mul_of_nonneg_right hu hp.1

/-- The elementary clock inequality recovers the classical ratio. -/
theorem basic_time (hc : c ≤ 1 - Real.exp (-1)) : c ≤ s.clock 1 := by
  by_contra! h
  let f (t : ℝ) := Real.exp (-t) * (1 - c + s.clock t)
  have hd (t : ℝ) : HasDerivAt f
      (Real.exp (-t) * (-1) * (1 - c + s.clock t) + Real.exp (-t) * s.live t) t :=
    (hasDerivAt_id' t).neg.exp.mul ((s.clock_deriv t).const_add (1 - c))
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt) ?_
    intro t ht
    have hu : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hl := s.clock_strict.monotoneOn hu.1 zero_le_one hu.2
    have hp := s.clock_le_paid hu.1 (hl.trans h.le)
    rw [s.balance hu.1]
    linarith only [mul_le_mul_of_nonneg_left hp (Real.exp_pos (-t)).le]
  have he := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [f, neg_zero, Real.exp_zero, s.clock_zero, add_zero, one_mul] at he
  linarith only [he, hc, mul_lt_mul_of_pos_left h (Real.exp_pos (-1))]

end Schedule

/-- A bound on the clock for every schedule gives the finite-support guarantee. -/
theorem of_clock (hn : 0 < n) (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (h : ∀ (w : Selector n) (s : Schedule I w c), c ≤ s.clock 1) :
    c * prophet I ≤ online I := by
  apply prophet_of_choice I hn
  intro w
  obtain ⟨s⟩ := schedule_nonempty I w hc
  exact s.sound (h w s)

/-- A finite-support check of the classical guarantee using only the elementary
pointwise clock estimate. -/
theorem classical_bound (hn : 0 < n) (I : Instance n) :
    (1 - Real.exp (-1)) * prophet I ≤ online I := by
  exact of_clock hn ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr zero_le_one)),
    sub_lt_self _ (Real.exp_pos _)⟩ fun _ s ↦ s.basic_time le_rfl

end Clock

end ProphetSeparation
