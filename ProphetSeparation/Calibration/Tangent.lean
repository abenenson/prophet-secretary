module

public import ProphetSeparation.Calibration.Residual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supporting lines for residual mass

The right slope at a knot counts only strictly active atoms. A common
supporting line works on both sides, including knots at zero.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration

open Clock Interpolation Set Finset

variable {n : ℕ} {I : Instance n} {w : Selector n}
    (s : Schedule I w (720 / 1000))

/-- Magnitude of a label's right slope in mass coordinates. -/
def loadAt (i : Fin n) (z : ℝ) : ℝ :=
  rate I s.x i (timeAt s z) / alive s i z

theorem alive_mono (i : Fin n) : MonotoneOn (alive s i) (Ici 0) :=
  fun _ ha _ hb hab ↦ survival_mono I s.x i ((timeAt_strict s).monotoneOn ha hb hab)

theorem own_secant (i : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∃ t ∈ Ioo a b, own s i b - own s i a = (b - a) / alive s i t := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (own s i) (fun z ↦ (alive s i z)⁻¹)
    hb ((own_cont s i).mono fun _ hx ↦ ha.trans hx.1)
    (fun _ hx ↦ own_deriv s i (ha.trans_lt hx.1))
  exact ⟨t, ht, by rw [div_eq_mul_inv, he, mul_div_cancel₀ _ (sub_pos.mpr hb).ne']⟩

/-- Tangent upper bound for the normalized area, including either endpoint. -/
theorem own_tangent (i : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    own s i b - own s i a ≤ (b - a) / alive s i a := by
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨t, ht, he⟩ := own_secant s i ha h
    rw [he]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr h.le) (alive_pos s i a)
      (alive_mono s i ha (ha.trans ht.1.le) ht.1.le)
  · simp
  obtain ⟨t, ht, he⟩ := own_secant s i hb h
  have hl := div_le_div_of_nonneg_left (sub_nonneg.mpr h.le) (alive_pos s i t)
    (alive_mono s i (hb.trans ht.1.le) ha ht.2.le)
  rw [← he] at hl
  rw [← neg_sub a b, neg_div]
  linarith

theorem mass_le_alive_own (i : Fin n) {z : ℝ} (hz : 0 ≤ z) :
    z ≤ alive s i z * own s i z := by
  have h := own_tangent s i hz le_rfl
  rw [own_zero, zero_sub, zero_sub, neg_div, neg_le_neg_iff, div_le_iff₀ (alive_pos s i z),
    mul_comm] at h
  exact h

theorem loadAt_nonneg (i : Fin n) (z : ℝ) : 0 ≤ loadAt s i z :=
  div_nonneg (rate_nonneg I s.x i _) (alive_pos s i z).le

/-- The supporting line of the sum of positive parts uses the active probability. -/
theorem excess_tangent (i : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    excess s i a - (b - a) * loadAt s i a ≤ excess s i b := by
  rw [excess_eq, Schedule.part, loadAt]
  have h := own_tangent s i ha hb
  have h' : s.bid (timeAt s a) i - rate I s.x i (timeAt s a) * own s i b ≤ excess s i b := by
    unfold Schedule.bid rate excess Law.mean
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun v hv ↦ ?_
    dsimp only
    rw [mul_assoc, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ ((I i).mass_nonneg v hv)
    split
    · simpa only [one_mul] using le_max_left (choiceProb I w i v - own s i b) 0
    · simp
  refine le_trans ?_ h'
  have hh := mul_le_mul_of_nonneg_left h (rate_nonneg I s.x i (timeAt s a))
  unfold own at hh ⊢
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

/-- Sum the supporting lines without any bound on the number of labels. -/
theorem residual_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    residual s a - (b - a) * ∑ i, loadAt s i a ≤ residual s b := by
  unfold residual
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun i _ ↦ excess_tangent s i ha hb

theorem total_load {z : ℝ} (hz : 0 ≤ z) :
    residual s z + z * ∑ i, loadAt s i z ≤ 1 := by
  simpa [residual_zero] using residual_tangent s hz le_rfl

theorem residual_dilate {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * residual s a - a * residual s b ≤ b - a := by
  have h := mul_le_mul_of_nonneg_left (residual_tangent s ha (ha.trans hab)) ha
  have h' := mul_le_mul_of_nonneg_left (total_load s ha) (sub_nonneg.mpr hab)
  linarith only [h, h']

/-- The product of mass and speed increases along the true clock. -/
theorem mass_speed_mono : MonotoneOn (fun z ↦ z * speed s z) (Ici 0) := by
  intro a ha b _ hab
  dsimp only [speed]
  rw [← mul_div_assoc a, ← mul_div_assoc b, div_le_div_iff₀ (s.live_pos (timeAt_nonneg s a))
    (s.live_pos (timeAt_nonneg s b)), live_residual, live_residual]
  linarith only [residual_dilate s ha hab, hab]

end ProphetSeparation.Calibration
