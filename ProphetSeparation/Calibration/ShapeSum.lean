module

public import ProphetSeparation.Calibration.Exponential
public import ProphetSeparation.Calibration.Upper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadrature for the normalized survival bounds
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Shape

open Set Mass

open Clock Interpolation

/-- Left endpoints of the 512 quadrature panels, plus the terminal endpoint. -/
def point (i : ℕ) : ℝ := i / 512

/-- One lower bound at every left endpoint. -/
def Lower (b : ℝ → ℝ) (a : ℕ) : Prop :=
  entry a 0 = 0 ∧ ∀ i < 512, val (step a i) ≤ b (point i)

theorem every_spec {f : ℕ → Bool} {m : ℕ} (h : Grid.every f m = true) :
    ∀ i < m, f i = true := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Grid.every, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 i hl

theorem point_zero : point 0 = 0 := by simp [point]

theorem point_last : point 512 = 1 := by norm_num [point]

theorem point_mem {i : ℕ} (hi : i ≤ 512) : point i ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold point; positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hi)⟩

theorem point_step (i : ℕ) : point (i+1) = point i + 1/512 := by
  unfold point
  push_cast
  ring

variable {b f : ℝ → ℝ} {i a : ℕ}

theorem int_on (hc : ContinuousOn f (Icc 0 1)) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 1) : IntervalIntegrable f MeasureTheory.volume x y :=
  (hc.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy

/-- Right endpoint of a panel is charged using its left endpoint rate. -/
theorem panel_le (hc : ContinuousOn f (Icc 0 1)) (hm : AntitoneOn f (Icc 0 1))
    (hi : i < 512) : (∫ x in point i..point (i+1), f x) ≤ f (point i) / 512 := by
  have hl := point_mem hi.le
  have hu := point_mem (i := i+1) hi
  have he : point i ≤ point (i+1) := by rw [point_step]; linarith
  refine (intervalIntegral.integral_mono_on he (int_on hc hl.1 he hu.2) intervalIntegrable_const
    (fun x hx ↦ hm hl (Icc_subset_Icc hl.1 hu.2 hx) hx.1)).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, point_step]
  ring

theorem Lower.integral (h : Lower b a) (hc : ContinuousOn b (Icc 0 1))
    (hm : MonotoneOn b (Icc 0 1)) (hi : i ≤ 512) :
    val (entry a i) / 512 ≤ ∫ x in (0 : ℝ)..point i, b x := by
  induction i with
  | zero => simp [point_zero, h.1, val]
  | succ i ih =>
    have hl := point_mem (Nat.le_of_succ_le hi)
    have hu := point_mem hi
    have he : point i ≤ point (i+1) := by rw [point_step]; linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (int_on hc le_rfl hl.1 hl.2)
      (int_on hc hl.1 he hu.2)]
    have hp := panel_le (f := fun x ↦ -b x) hc.neg (fun x hx y hy hxy ↦ neg_le_neg (hm hx hy hxy))
      (i := i) hi
    rw [intervalIntegral.integral_neg] at hp
    have hw : entry a (i + 1) ≤ entry a i + step a i := by unfold step; omega
    have hb := val_mono hw
    rw [show val (entry a i + step a i) = val (entry a i) + val (step a i) by
      simp [val, add_div]] at hb
    linarith only [hb, hp, ih (by omega), h.2 i hi]

theorem Lower.reciprocal (h : Lower b a) (hc : ContinuousOn b (Icc 0 1))
    (hm : MonotoneOn b (Icc 0 1)) (hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
    (he : ∀ j < 512, 0 < step a j) (hi : i ≤ 512) :
    (∫ x in (0 : ℝ)..point i, (b x)⁻¹) ≤ val (bill a i) / 512 := by
  have hv : ContinuousOn (fun x ↦ (b x)⁻¹) (Icc 0 1) := hc.inv₀ fun x hx ↦ (hp x hx).ne'
  have ha : AntitoneOn (fun x ↦ (b x)⁻¹) (Icc 0 1) :=
    fun x hx y hy hxy ↦ inv_anti₀ (hp x hx) (hm hx hy hxy)
  induction i with
  | zero => simp [point_zero, bill, val]
  | succ i ih =>
    have hl := point_mem (Nat.le_of_succ_le hi)
    have hu := point_mem hi
    have hs : point i ≤ point (i+1) := by rw [point_step]; linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (int_on hv le_rfl hl.1 hl.2)
      (int_on hv hl.1 hs hu.2), bill]
    have hd := div_up (S*S) (step a i) (he i hi)
    have h₀ : 0 < val (step a i) := div_pos (Nat.cast_pos.mpr (he i hi)) scale_pos
    have hu' : (b (point i))⁻¹ ≤ val (Grid.up (S*S) (step a i)) := by
      refine (inv_anti₀ h₀ (h.2 i hi)).trans ?_
      rw [inv_le_iff_one_le_mul₀ h₀]
      unfold val
      have := scale_pos
      field_simp
      simpa [mul_comm, sq] using hd
    have ht := panel_le hv ha (i := i) hi
    rw [show ∀ x y, val (x + y) = val x + val y by intros; simp [val, add_div]]
    linarith only [ht, hu', ih (by omega)]

/-- Both moment bounds from the last lower witness. -/
theorem Lower.finish (h : Lower b a) (hc : ContinuousOn b (Icc 0 1))
    (hm : MonotoneOn b (Icc 0 1)) (hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
    (he : Shape.finish a = true) :
    61 / 100 ≤ (∫ x in (0 : ℝ)..1, b x) ∧ (∫ x in (0 : ℝ)..1, (b x)⁻¹) ≤ 37 / 20 := by
  simp only [Shape.finish, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨hpos, hl⟩, hu⟩ := he
  have h1 := h.integral hc hm (i := 512) le_rfl
  have h2 := h.reciprocal hc hm hp (fun j hj ↦ of_decide_eq_true (every_spec hpos j hj))
    (i := 512) le_rfl
  rw [point_last] at h1 h2
  refine ⟨le_trans ?_ h1, h2.trans ?_⟩
  · have h' := (Nat.cast_le (α := ℝ)).mpr hl
    simp only [val, S, Nat.cast_mul, Nat.cast_ofNat] at h' ⊢
    linarith only [h']
  · have h' := (Nat.cast_le (α := ℝ)).mpr hu
    simp only [val, S, Nat.cast_mul, Nat.cast_ofNat] at h' ⊢
    linarith only [h']

end ProphetSeparation.Calibration.Shape
