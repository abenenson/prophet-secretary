module

public import ProphetSeparation.Chain
public import ProphetSeparation.Pointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cubic clock constraint

The mixed terms in the curvature test cancel. Completing a square leaves
a nonnegative remainder for all scales up to four fifths.
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace Clock

/-- Half of the reciprocal survival factor at the trial endpoint, scaled by `c`. -/
def alpha (c H : ℝ) : ℝ := c / (2 * (1 - c + c * H))

/-- The pointwise cubic after the own-absence estimate. -/
def cubic (c H b y : ℝ) : ℝ := (1 - c * (b - y)) * y * (1 - alpha c H * y)

private def first (c H b y : ℝ) : ℝ :=
  (1 - c * (b - y)) * (1 - 2 * alpha c H * y) + c * y * (1 - alpha c H * y)

private def second (c H b y : ℝ) : ℝ :=
  2 * (c * (1 - 2 * alpha c H * y) - alpha c H * (1 - c * (b - y)))

variable {c h H b y : ℝ}

theorem alpha_spec (hc : 0 < c) (hc1 : c < 1) (hH : H ∈ Set.Icc (0 : ℝ) 1) :
    0 < alpha c H ∧ 2 * alpha c H * (1 - c + c * H) = c ∧
      2 * alpha c H * H ≤ c ∧ c ≤ 2 * alpha c H := by
  have hB : 0 < 1 - c + c * H := add_pos_of_pos_of_nonneg (sub_pos.mpr hc1)
    (mul_nonneg hc.le hH.1)
  have ha : 0 < alpha c H := div_pos hc (mul_pos zero_lt_two hB)
  have he : 2 * alpha c H * (1 - c + c * H) = c := by unfold alpha; field_simp
  refine ⟨ha, he, ?_, ?_⟩
  · have hl : H ≤ 1 - c + c * H := by
      linarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (sub_nonneg.mpr hH.2)]
    exact (mul_le_mul_of_nonneg_left hl (mul_nonneg zero_le_two ha.le)).trans_eq he
  · have hu : 1 - c + c * H ≤ 1 := by linarith only [mul_le_of_le_one_right hc.le hH.2]
    exact he.ge.trans (mul_le_of_le_one_right (mul_nonneg zero_le_two ha.le) hu)

private theorem cubic_deriv (c H b y : ℝ) :
    HasDerivAt (cubic c H b) (first c H b y) y := by
  have hi := hasDerivAt_id' y
  have hs := (((hi.const_sub b).const_mul c).const_sub 1)
  have hr := ((hi.const_mul (alpha c H)).const_sub 1)
  convert (hs.fun_mul hi).fun_mul hr using 1
  · rfl
  unfold first
  ring

private theorem first_deriv (c H b y : ℝ) :
    HasDerivAt (first c H b) (second c H b y) y := by
  have hi := hasDerivAt_id' y
  have hs := (((hi.const_sub b).const_mul c).const_sub 1)
  have hr := ((hi.const_mul (alpha c H)).const_sub 1)
  have ht := ((hi.const_mul (2 * alpha c H)).const_sub 1)
  convert (hs.fun_mul ht).fun_add ((hi.const_mul c).fun_mul hr) using 1
  · rfl
  unfold second
  ring

private theorem curvature (hc : 0 < c) (hc8 : c ≤ 4 / 5)
    (hH : H ∈ Set.Icc (0 : ℝ) 1) (hy : y ≤ H) :
    0 ≤ first c H b y ^ 2 + second c H b y * (H - cubic c H b y) := by
  obtain ⟨ha, he, hu, _⟩ := alpha_spec hc (by linarith) hH
  let z := 2 * alpha c H * H
  let s := 1 - c * (b - y)
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg zero_le_two ha.le) hH.1
  have hr : 0 ≤ 2 * (1 - c) - z / 2 + 2 * c * (H - y) := by
    apply add_nonneg _ (mul_nonneg (mul_nonneg zero_le_two hc.le) (sub_nonneg.mpr hy))
    dsimp only [z]
    linarith
  have hid : first c H b y ^ 2 + second c H b y * (H - cubic c H b y) =
      (s - z) ^ 2 / 2 + (s * (1 - 2 * alpha c H * y)) ^ 2 / 2 +
        (c * y * (1 - alpha c H * y)) ^ 2 + z * (2 * (1 - c) - z / 2 + 2 * c * (H - y)) := by
    dsimp only [first, second, cubic, s, z]
    linear_combination -2 * H * he
  rw [hid]
  exact add_nonneg (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
    (div_nonneg (sq_nonneg _) zero_le_two)) (sq_nonneg _)) (mul_nonneg hz hr)

/-- Increasing and log-slack convex for every relevant trial endpoint. -/
theorem cubic_shape (hc : 0 < c) (hc8 : c ≤ 4 / 5)
    (hh : 0 < h) (hl : h ≤ H) (hu : H ≤ 1) (hb : b ≤ 1) :
    ∃ d e, Chain.Shape h (min b H) (cubic c H b) d e := by
  have hH : H ∈ Set.Icc (0 : ℝ) 1 := ⟨hh.le.trans hl, hu⟩
  obtain ⟨ha, _, hz, _⟩ := alpha_spec hc (by linarith) hH
  refine ⟨first c H b, second c H b, fun y _ ↦ cubic_deriv _ _ _ _,
    fun y _ ↦ first_deriv _ _ _ _, ?_, ?_⟩
  · intro y hy
    have hyH := hy.2.trans (min_le_right b H)
    have hs : 0 < 1 - c * (b - y) := by
      have hb' := (sub_le_self b hy.1).trans hb
      linarith only [hc8, mul_le_of_le_one_right hc.le hb']
    have ht := mul_le_mul_of_nonneg_left hyH (mul_nonneg zero_le_two ha.le)
    unfold first
    exact add_pos_of_pos_of_nonneg (mul_pos hs (by linarith only [ht, hz, hc8]))
      (mul_nonneg (mul_nonneg hc.le hy.1) (by linarith only [ht, hz, hc8]))
  · intro y hy hψ
    rcases le_total 0 (second c H b y) with he | he
    · exact add_nonneg (sq_nonneg _) (mul_nonneg he (sub_nonneg.mpr hψ.le))
    · have hg := curvature (b := b) hc hc8 hH (hy.2.trans (min_le_right _ _))
      exact hg.trans (add_le_add le_rfl
        (mul_le_mul_of_nonpos_left (sub_le_sub hl le_rfl) he))

/-- A partition potential gives a pointwise progress guarantee for every finite
schedule, whether or not the trial endpoint bounds its actual progress. -/
theorem Schedule.progress_ge {n : ℕ} {I : Instance n} {w : Selector n} (s : Schedule I w c)
    (hc : 0 < c) (hc8 : c ≤ 4 / 5) {t : ℝ} (ht : 0 ≤ t)
    (hh : 0 < h) (hk : s.clock t = c * h) (hl : h ≤ H) (hu : H ≤ 1)
    {f : ℝ → ℝ} (hf : Chain.Potential h H (cubic c H) f) :
    f 1 ≤ s.progress t := by
  rcases le_total H (s.progress t) with hA | hA
  · exact hf.last.trans hA
  rw [s.progress_eq hc]
  refine Chain.partition (q := fun i ↦ 1 - rate I s.x i t) hh hf (s.bid_nonneg t)
    (fun i ↦ sub_nonneg.mpr (s.rate_le_one t i)) (fun i ↦ s.part_nonneg i ht)
    (fun i ↦ cubic_shape hc hc8 hh hl hu ((s.bid_le_rate t i).trans (s.rate_le_one t i)))
    ?_ (s.subset_bound t)
  intro i _
  rw [sub_sub_cancel, cubic]
  have hb := s.knot_bound hc i ht hk hA
  have hB := add_pos_of_pos_of_nonneg (sub_pos.mpr s.scale.2)
    (mul_nonneg hc.le (hh.le.trans hl))
  unfold alpha
  field_simp
  linarith only [hb]

end Clock

end ProphetSeparation
