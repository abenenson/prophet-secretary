module

public import ProphetSeparation.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise data for the finite-support clock

At one fixed remaining time, use as eligibility the types whose window contains
that instant. The offline winning mass of eligible types is `bid`, the portion
credited by that instant is `part`. The total normalized credit is `progress`.
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace Clock.Schedule

open Finset Set

variable {n : ℕ} {I : Instance n} {w : Selector n} {c : ℝ} (s : Schedule I w c)

/-- Offline probability that this identity wins and is eligible. -/
def bid (t : ℝ) (i : Fin n) : ℝ :=
  (I i).mean fun v ↦ if t < s.x i v then choiceProb I w i v else 0

/-- Normalized credit to the types still eligible at this instant. -/
def part (t : ℝ) (i : Fin n) : ℝ := rate I s.x i t * area I s.x i t / c

/-- Fraction of the target probability already credited in remaining time. -/
def progress (t : ℝ) : ℝ := s.paid t / c

theorem subset_bound (t : ℝ) (J : Finset (Fin n)) :
    ∑ i ∈ J, s.bid t i ≤ 1 - ∏ i ∈ J, (1 - rate I s.x i t) := by
  exact border I w J (fun i v ↦ t < s.x i v)

theorem bid_nonneg (t : ℝ) (i : Fin n) : 0 ≤ s.bid t i := by
  unfold bid Law.mean
  refine sum_nonneg fun v hv ↦ mul_nonneg ((I i).mass_nonneg v hv) ?_
  by_cases he : t < s.x i v <;> simp [he, (choiceProb_mem I w i v).1]

theorem bid_le_rate (t : ℝ) (i : Fin n) : s.bid t i ≤ rate I s.x i t := by
  unfold bid rate Law.mean
  refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ ((I i).mass_nonneg v hv)
  by_cases he : t < s.x i v <;> simp [he, (choiceProb_mem I w i v).2]

theorem rate_le_one (t : ℝ) (i : Fin n) : rate I s.x i t ≤ 1 := by
  unfold rate Law.mean
  conv_rhs => rw [← (I i).total]
  refine sum_le_sum fun v hv ↦ mul_le_of_le_one_right ((I i).mass_nonneg v hv) ?_
  by_cases he : t < s.x i v <;> simp [he]

theorem total_bid_le_one (t : ℝ) : ∑ i, s.bid t i ≤ 1 := by
  exact (s.subset_bound t Finset.univ).trans
    (sub_le_self 1 (prod_nonneg fun i _ ↦ sub_nonneg.mpr (s.rate_le_one t i)))

theorem area_deriv (i : Fin n) (t : ℝ) :
    HasDerivAt (area I s.x i) (others I s.x i t) t := by
  have hf := others_continuous I s.x i
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem area_nonneg (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ area I s.x i t := by
  exact intervalIntegral.integral_nonneg ht fun _ hu ↦ (s.others_pos i hu.1).le

theorem part_nonneg (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s.part t i := by
  exact div_nonneg (mul_nonneg (rate_nonneg I s.x i t) (s.area_nonneg i ht)) s.scale.1

theorem others_mono (i : Fin n) : MonotoneOn (others I s.x i) (Set.Ici 0) := by
  intro u hu t _ hut
  exact prod_le_prod₀ (fun j _ ↦ (s.survival_pos j hu).le)
    (fun j _ ↦ survival_mono I s.x j hut)

theorem others_le_one (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : others I s.x i t ≤ 1 := by
  exact prod_le_one₀ (fun j _ ↦ (s.survival_pos j ht).le)
    (fun j _ ↦ survival_le_one I s.x j t)

theorem area_sub_le (i : Fin n) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    area I s.x i t - area I s.x i u ≤ (t - u) * others I s.x i t := by
  have hf := others_continuous I s.x i
  unfold area
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  calc
    _ ≤ ∫ _v in u..t, others I s.x i t :=
      intervalIntegral.integral_mono_on hut (hf.intervalIntegrable _ _) intervalIntegrable_const
        fun _ hv ↦ s.others_mono i (hu.trans hv.1) (hu.trans hut) hv.2
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

theorem part_le_bid (hc : 0 < c) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    s.part t i ≤ s.bid t i := by
  apply (div_le_iff₀ hc).mpr
  unfold bid rate Law.mean
  rw [Finset.sum_mul, Finset.sum_mul]
  refine sum_le_sum fun v hv ↦ ?_
  by_cases he : t < s.x i v
  · have ha := (s.area_strict i).monotoneOn ht (s.duration i v).1 he.le
    rw [s.exactArea] at ha
    simp only [ite_eq_left he, mul_one, mul_assoc]
    rw [mul_comm (choiceProb I w i v)]
    exact mul_le_mul_of_nonneg_left ha ((I i).mass_nonneg v hv)
  · simp [he]

theorem mul_part (hc : 0 < c) (t : ℝ) (i : Fin n) :
    c * s.part t i = rate I s.x i t * area I s.x i t := by
  exact mul_div_cancel₀ _ hc.ne'


theorem share_eq (hc : 0 < c) (t : ℝ) (i : Fin n) :
    s.share i t = c * ((I i).mean (choiceProb I w i) - s.bid t i + s.part t i) := by
  rw [mul_add, s.mul_part hc]
  unfold share bid rate Law.mean
  rw [← sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases h : t < s.x i v
  · simp [h, min_eq_left h.le]
  · simp [h, min_eq_right (le_of_not_gt h), s.exactArea, mul_left_comm]

/-- Decomposition into the ineligible mass and the contribution of the remaining types. -/
theorem progress_eq (hc : 0 < c) (t : ℝ) :
    s.progress t = 1 - ∑ i, s.bid t i + ∑ i, s.part t i := by
  unfold progress paid
  simp_rw [s.share_eq hc]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hc.ne', sum_add_distrib, sum_sub_distrib,
    choice_total]

theorem part_le_progress (hc : 0 < c) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    s.part t i ≤ s.progress t := by
  rw [s.progress_eq hc]
  exact (single_le_sum (fun j _ ↦ s.part_nonneg j ht) (mem_univ i)).trans
    (le_add_of_nonneg_left (sub_nonneg.mpr (s.total_bid_le_one t)))

theorem progress_le_one (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) : s.progress t ≤ 1 := by
  rw [s.progress_eq hc]
  have h : ∑ i, s.part t i ≤ ∑ i, s.bid t i :=
    sum_le_sum fun i _ ↦ s.part_le_bid hc i ht
  exact (add_le_add le_rfl h).trans_eq (sub_add_cancel _ _)

theorem live_progress (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    s.live t = 1 - c + c * s.progress t := by
  rw [s.balance ht, progress, mul_div_cancel₀ _ hc.ne']

/-- Looking toward the start of the game bounds the current survival by the
remaining offline mass of this identity. -/
theorem survival_bound (hc : 0 < c) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    survival I s.x i t ≤ 1 - c * (s.bid t i - s.part t i) := by
  rw [survival, mul_sub, s.mul_part hc]
  apply sub_le_sub le_rfl
  unfold bid rate Law.mean
  rw [Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun v hv ↦ ?_
  by_cases he : t < s.x i v
  · have ha := s.area_sub_le i ht he.le
    rw [s.exactArea] at ha
    have hb := ha.trans (mul_le_of_le_one_right (sub_nonneg.mpr he.le)
      (s.others_le_one i (s.duration i v).1))
    simp only [ite_eq_left he, mul_one, max_eq_left (sub_nonneg.mpr he.le)]
    rw [mul_left_comm c, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hb ((I i).mass_nonneg v hv)
  · simp [he, max_eq_right (sub_nonpos.mpr (le_of_not_gt he))]

/-- Looking toward the end, all currently eligible types stay eligible. -/
theorem survival_diff (i : Fin n) {u t : ℝ} (hut : u ≤ t) :
    rate I s.x i t * (t - u) ≤ survival I s.x i t - survival I s.x i u := by
  unfold survival rate Law.mean
  rw [sub_sub_sub_cancel_left, ← sum_sub_distrib, Finset.sum_mul]
  refine sum_le_sum fun v hv ↦ ?_
  rw [mul_assoc, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ ((I i).mass_nonneg v hv)
  by_cases he : t < s.x i v
  · simp only [ite_eq_left he, one_mul, max_eq_left (sub_nonneg.mpr he.le),
      max_eq_left (sub_nonneg.mpr (hut.trans he.le))]
    exact le_of_eq (by ring)
  · simp only [ite_eq_right he, zero_mul, sub_nonneg]
    exact max_le_max (sub_le_sub le_rfl hut) le_rfl

theorem own_loss (i : Fin n) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    rate I s.x i t * (area I s.x i t - area I s.x i u) ≤
      (survival I s.x i t - survival I s.x i u) * others I s.x i t := by
  have h := mul_le_mul_of_nonneg_left (s.area_sub_le i hu hut) (rate_nonneg I s.x i t)
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (s.survival_diff i hut)
    (s.others_pos i (hu.trans hut)).le)


/-- Integrating the loss due to the label's own absence. The quadratic primitive
avoids a change-of-variables theorem at simultaneous switches. -/
theorem integral_gain (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    2 * others I s.x i t * s.clock t ≤
      (2 * s.live t - rate I s.x i t * area I s.x i t) * area I s.x i t := by
  let r := rate I s.x i t
  let k := 2 * s.live t - 2 * r * area I s.x i t
  let f (u : ℝ) := 2 * others I s.x i t * s.clock u
  let g (u : ℝ) := (k + r * area I s.x i u) * area I s.x i u
  have df (u : ℝ) : HasDerivAt f (2 * others I s.x i t * s.live u) u :=
    (s.clock_deriv u).const_mul _
  have dg (u : ℝ) : HasDerivAt g
      (r * others I s.x i u * area I s.x i u +
       (k + r * area I s.x i u) * others I s.x i u) u :=
    (((s.area_deriv i u).const_mul r).const_add k).fun_mul (s.area_deriv i u)
  have h0 : f 0 ≤ g 0 := by simp [f, g, s.clock_zero, area]
  have he : f t ≤ g t := by
    refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (fun u _ ↦ (df u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (df u).hasDerivWithinAt) h0
      (fun u _ ↦ (dg u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (dg u).hasDerivWithinAt) ?_ ⟨ht, le_rfl⟩
    intro u hu
    dsimp only [k, r]
    rw [s.live_eq i u, s.live_eq i t]
    linarith only [mul_le_mul_of_nonneg_right (s.own_loss i hu.1 hu.2.le)
      (s.others_pos i hu.1).le]
  dsimp only [f, g, k, r] at he
  linarith only [he]

/-- The stronger one-label constraint at any normalized knot `h`. -/
theorem gain (hc : 0 < c) (i : Fin n) {t h : ℝ} (ht : 0 ≤ t) (hk : s.clock t = c * h) :
    2 * s.live t * h * rate I s.x i t ≤
      survival I s.x i t * s.part t i * (2 * s.live t - c * s.part t i) := by
  have hb := mul_le_mul_of_nonneg_left (s.integral_gain i ht)
    (mul_nonneg (s.survival_pos i ht).le (rate_nonneg I s.x i t))
  rw [hk, ← s.mul_part hc] at hb
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = survival I s.x i t * rate I s.x i t *
        (2 * others I s.x i t * (c * h)) := by rw [s.live_eq i]; ring
    _ ≤ _ := hb
    _ = _ := by
      have he := s.mul_part hc t i
      linear_combination -(survival I s.x i t * (2 * s.live t - c * s.part t i)) * he

/-- Replace survival and total credit by upper bounds. The resulting inequality
depends only on the local eligible and winning masses and the trial endpoint. -/
theorem knot_bound (hc : 0 < c) (i : Fin n) {t h H : ℝ} (ht : 0 ≤ t)
    (hk : s.clock t = c * h) (hH : s.progress t ≤ H) :
    2 * (1 - c + c * H) * h * rate I s.x i t ≤
      (1 - c * (s.bid t i - s.part t i)) * s.part t i *
        (2 * (1 - c + c * H) - c * s.part t i) := by
  let B := 1 - c + c * H
  have hB : s.live t ≤ B := by
    rw [s.live_progress hc ht]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hH hc.le)
  have hy := s.part_nonneg i ht
  have hp := s.live_pos ht
  have ho := s.survival_pos i ht
  have hcy : c * s.part t i ≤ s.live t := by
    rw [s.live_progress hc ht]
    exact (mul_le_mul_of_nonneg_left (s.part_le_progress hc i ht) hc.le).trans
      (le_add_of_nonneg_left (sub_nonneg.mpr s.scale.2.le))
  have hz : 0 ≤ 2 * B - c * s.part t i := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (s.survival_bound hc i ht) hy) hz)
  apply le_of_mul_le_mul_left _ hp
  have he := mul_le_mul_of_nonneg_left (s.gain hc i ht hk) (hp.le.trans hB)
  have hd := mul_nonneg (mul_nonneg (mul_nonneg ho.le hy) (mul_nonneg hc.le hy))
    (sub_nonneg.mpr hB)
  change s.live t * (2 * B * h * rate I s.x i t) ≤ _
  dsimp only [B] at *
  linarith only [he, hd]

end Clock.Schedule

end ProphetSeparation
