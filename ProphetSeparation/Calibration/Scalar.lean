module

public import ProphetSeparation.Calibration.Checked
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar comparison of the first two inverse moments

The comparison first reduces the second moment to a grid lower bound.
The resulting coefficient has a certified sign, allowing coefficientwise
bounds in the hazard. The last step uses the covariance inequality.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Quadratic

/-- Logarithmic derivative of the comparison factor, in terminal survival units. -/
def elasticity (j r x α l : ℝ) :=
  (1 + 2 * x * r + α * x * j * (j - 1) / (l * (1 + x))) / (1 + x * j)

/-- Range of the normalized moments and terminal parameters. -/
structure Range (j r x α l : ℝ) : Prop where
  one : 1 ≤ j
  top : j ≤ 37 / 20
  variance : j ^ 2 ≤ r
  hazard : 0 ≤ x
  cap : x ≤ 261 / 100
  decay : 0 ≤ α
  slope : α ≤ 1 - x / (261 / 100)
  length : 61 / 100 ≤ l

variable {j r x α l : ℝ}

theorem Range.j_pos (H : Range j r x α l) : 0 < j := zero_lt_one.trans_le H.one

theorem Range.r_pos (H : Range j r x α l) : 0 < r := (pow_pos H.j_pos 2).trans_le H.variance

theorem Range.l_pos (H : Range j r x α l) : 0 < l :=
  lt_of_lt_of_le (by norm_num) H.length

theorem Range.elasticity_pos (H : Range j r x α l) : 0 < elasticity j r x α l := by
  have := H.j_pos
  have := H.r_pos
  have := H.l_pos
  have := H.hazard
  have := H.decay
  have := sub_nonneg.mpr H.one
  unfold elasticity
  positivity

theorem Range.elasticity_le (H : Range j r x α l) : elasticity j r x α l * j ≤ 2 * r := by
  have hj := H.j_pos
  have hx := H.hazard
  have ha := H.decay
  have hl := H.l_pos
  have hp := sub_nonneg.mpr H.one
  have he : α * x * j * (j - 1) / (l * (1 + x)) ≤ j * (j - 1) / (61 / 100) := by
    rw [show α * x * j * (j - 1) / (l * (1 + x)) =
      α * (x / (1 + x)) * j * (j - 1) / l by field_simp]
    rw [show j * (j - 1) / (61 / 100) = 1 * 1 * j * (j - 1) / (61 / 100) by ring]
    gcongr
    · linarith only [H.slope, hx]
    · exact (div_le_one (by positivity)).mpr (by linarith)
    · exact H.length
  have hb : 1 + j * (j - 1) / (61 / 100) ≤ 2 * j := by
    nlinarith only [H.one, H.top, mul_nonneg hp (sub_nonneg.mpr H.top)]
  rw [elasticity, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [H.variance, mul_le_mul_of_nonneg_right (by linarith only [he, hb] :
    1 + α * x * j * (j - 1) / (l * (1 + x)) ≤ 2 * j) hj.le]

private theorem affine_compare {A B t b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hj : 0 < j) (hb : j ≤ b) (ht : 0 < t) (hr : t ≤ r) :
    (A + B * r) * offset j r ≤ (A + B * t) * offset b t := by
  have hr' := ht.trans_le hr
  have hb' := hj.trans_le hb
  let d (a : ℝ) := a ^ 3 / 2 + a ^ 2 / (261 / 100)
  have eq (a u : ℝ) (hu : 0 < u) :
      (A + B * u) * offset a u =
      A * (d a / u) + B * d a - (A + B * u) / (261 / 100) := by
    unfold offset d
    field_simp
    ring
  have hd : d j ≤ d b := by unfold d; gcongr
  have hd₀ : 0 ≤ d j := by unfold d; positivity
  rw [eq j r hr', eq b t ht]
  gcongr

private theorem penalty {a b : ℝ} (H : Range j r x α l) (ha : 1 ≤ a) (ha' : a ≤ j)
    (hb : j ≤ b) : α * x * j * (j - 1) / l ≤
      b * (b - 1) / (61 / 100) * x - a * (a - 1) / (61 / 100 * (261 / 100)) * x ^ 2 := by
  have hx := H.hazard
  have hj := H.j_pos
  have hm := sub_nonneg.mpr H.one
  have hu : 0 ≤ 1 - x / (261 / 100) := H.decay.trans H.slope
  calc
    _ ≤ (1 - x / (261 / 100)) * x * j * (j - 1) / (61 / 100) := by
      gcongr
      · exact H.slope
      · exact H.length
    _ = j * (j - 1) / (61 / 100) * x -
          j * (j - 1) / (61 / 100 * (261 / 100)) * x ^ 2 := by ring
    _ ≤ _ := by
      have := sub_nonneg.mpr ha
      have := hj.trans_le hb
      have := zero_lt_one.trans_le ha
      gcongr

theorem Range.cost (H : Range j r x α l) {k : ℝ} (hk : 0 ≤ k)
    (he : k * j = Real.exp k - 1) (hz : k = 0 → j = 1) (hr : reference j k ≤ r) :
    ((1 + x) * (1 + 2 * x * r) + α * x * j * (j - 1) / l) * offset j r ≤
      j * (1 + x * j) ^ 2 := by
  obtain ⟨i, hi', hk', ha, hb⟩ := enclose hk he hz H.top
  let a := lo i
  let b := hi i
  let t := reference a (node i)
  have ha₁ : 1 ≤ a := one_le_lo i
  have ha₀ : 0 < a := zero_lt_one.trans_le ha₁
  have hj := H.j_pos
  have hn := node_nonneg i
  have hx := H.hazard
  have hm := sub_nonneg.mpr H.one
  have hd := H.decay
  have hl := H.l_pos
  have ht : 0 < t := by unfold t reference; positivity
  have ht' : t ≤ r := by
    refine le_trans ?_ hr
    change a ≤ j at ha
    unfold t reference
    gcongr
  obtain ⟨hM, _, hq⟩ := lower_poly hi' hx H.cap
  have hp := penalty H ha₁ ha hb
  let A := 1 + x + α * x * j * (j - 1) / l
  let B := (1 + x) * 2 * x
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ = (A + B * r) * offset j r := by unfold A B; ring
    _ ≤ (A + B * t) * offset b t := affine_compare hA hB hj hb ht ht'
    _ ≤ a * (1 + x * a) ^ 2 := by
      unfold A B t a b
      linarith only [hq, mul_le_mul_of_nonneg_right hp hM]
    _ ≤ _ := by change a ≤ j at ha; gcongr

theorem Range.scalar (H : Range j r x α l) {k : ℝ} (hk : 0 ≤ k)
    (he : k * j = Real.exp k - 1) (hz : k = 0 → j = 1) (hr : reference j k ≤ r) :
    j * (j - 1) / (1 + x) ≤ j ^ 2 - elasticity j r x α l * offset j r := by
  have hx := H.hazard
  have hj := H.j_pos
  have hl := H.l_pos
  have h := H.cost hk he hz hr
  generalize offset j r = M at *
  unfold elasticity
  field_simp at h ⊢
  linarith only [h]

/-- Scalar increment comparison after reflecting the triangular integral
and bounding its covariance with the inverse survival. -/
theorem Range.increment (H : Range j r x α l) {k M N : ℝ} (hk : 0 ≤ k)
    (he : k * j = Real.exp k - 1) (hz : k = 0 → j = 1) (hr : reference j k ≤ r)
    (hN : j ^ 2 ≤ 2 * N) (hM : (r - j ^ 2) / (261 / 100) ≤ j * N - r * M) :
    j * (j - 1) / (1 + x) ≤ 2 * N - elasticity j r x α l * M := by
  refine (H.scalar hk he hz hr).trans ?_
  apply le_of_mul_le_mul_left _ H.r_pos
  have ht := mul_nonneg (sub_nonneg.mpr H.elasticity_le) (sub_nonneg.mpr hN)
  have hu := mul_le_mul_of_nonneg_left hM H.elasticity_pos.le
  have ho : r * offset j r = j ^ 3 / 2 - (r - j ^ 2) / (261 / 100) :=
    mul_div_cancel₀ _ H.r_pos.ne'
  generalize elasticity j r x α l = E at *
  linarith only [ht, hu, congrArg (fun y ↦ E * y) ho]

end ProphetSeparation.Calibration.Quadratic
