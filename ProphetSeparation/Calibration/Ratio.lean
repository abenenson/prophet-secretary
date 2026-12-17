module

public import ProphetSeparation.Calibration.Pairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for a ratio of affine functions

The sign of the determinant is fixed on the panel. With a decreasing
positive denominator the ratio bends upward on increasing panels and
downward on decreasing ones.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open intervalIntegral Interpolation

/-- Representation of a ratio restricted to one panel. -/
structure Fractional (W : ℝ → ℝ) (a b : ℝ) : Prop where
  factors : ∃ U C : ℝ → ℝ, ∃ u c : ℝ,
    Straight U a b u ∧ Straight C a b c ∧ AntitoneOn U (Icc a b) ∧
    (∀ x ∈ Icc a b, 0 < U x) ∧ ∀ x ∈ Icc a b, C x = W x * U x

variable {W : ℝ → ℝ} {a b c d x y : ℝ}

theorem mix_within {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : mix p x y ∈ Icc a b := by
  constructor
  · simpa [mix_eq] using mix_mono hp hx.1 hy.1
  simpa [mix_eq] using mix_mono hp hx.2 hy.2

theorem Fractional.restrict (h : Fractional W a b) (ha : a ≤ c) (hb : d ≤ b) :
    Fractional W c d := by
  obtain ⟨U, C, u, v, hU, hC, hm, hp, he⟩ := h.factors
  have hs := Icc_subset_Icc ha hb
  exact ⟨U, C, u, v, hU.mono ha hb, hC.mono ha hb, hm.mono hs,
    fun _ hx ↦ hp _ (hs hx), fun _ hx ↦ he _ (hs hx)⟩

theorem Fractional.direction (h : Fractional W a b) :
    AntitoneOn W (Icc a b) ∨ StrictMonoOn W (Icc a b) := by
  obtain ⟨U, C, u, v, hU, hC, _, hp, he⟩ := h.factors
  have ha (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) :
      (W y - W x) * (U x * U y) = (v * U a - u * C a) * (y - x) := by
    calc
      _ = C y * U x - C x * U y := by rw [he x hx, he y hy]; ring
      _ = _ := by rw [hU.eq hx, hU.eq hy, hC.eq hx, hC.eq hy]; ring
  rcases le_or_gt (v * U a - u * C a) 0 with hs | hs
  · left
    intro x hx y hy hxy
    apply sub_nonpos.mp
    exact nonpos_of_mul_nonpos_left ((ha x hx y hy).trans_le
      (mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hxy))) (mul_pos (hp x hx) (hp y hy))
  right
  intro x hx y hy hxy
  apply sub_pos.mp
  exact pos_of_mul_pos_left ((ha x hx y hy).trans_gt (mul_pos hs (sub_pos.mpr hxy)))
    (mul_pos (hp x hx) (hp y hy)).le

theorem Fractional.between (h : Fractional W a b) (hx : x ∈ Icc a b) :
    W x ∈ Icc (min (W a) (W b)) (max (W a) (W b)) := by
  have ha := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hb := right_mem_Icc.mpr (hx.1.trans hx.2)
  rcases h.direction with hm | hm
  · exact ⟨(min_le_right _ _).trans (hm hx hb hx.2), (hm ha hx hx.1).trans (le_max_left _ _)⟩
  exact ⟨(min_le_left _ _).trans (hm.monotoneOn ha hx hx.1),
    (hm.monotoneOn hx hb hx.2).trans (le_max_right _ _)⟩

theorem Fractional.bend (h : Fractional W a b) :
    ∃ U, (∀ z ∈ Icc a b, 0 < U z) ∧ AntitoneOn U (Icc a b) ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ p ∈ Icc (0 : ℝ) 1,
    (mix p (W x) (W y) - W (mix p x y)) * U (mix p x y) =
      p * (1 - p) * ((U x - U y) * (W y - W x)) := by
  obtain ⟨U, C, u, v, hU, hC, hm, hp, he⟩ := h.factors
  refine ⟨U, hp, hm, ?_⟩
  intro x hx y hy p ht
  rw [sub_mul, ← he _ (mix_within ht hx hy), hC.interpolate ht hx hy,
    hU.interpolate ht hx hy, he x hx, he y hy]
  unfold mix
  ring

theorem Fractional.rising (h : Fractional W a b) (hab : a < b) (hw : W a < W b) :
    Chord W a b := by
  obtain ⟨U, hp, ha, he⟩ := h.bend
  have hm := (h.direction.resolve_left fun hm ↦
    hw.not_ge (hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le)).monotoneOn
  intro x hx y hy p ht
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (hp _ (mix_within ht hx hy))
  rw [he x hx y hy p ht]
  apply mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  rcases le_total x y with h | h
  · exact mul_nonneg (sub_nonneg.mpr (ha hx hy h)) (sub_nonneg.mpr (hm hx hy h))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha hy hx h)) (sub_nonpos.mpr (hm hy hx h))

theorem Fractional.falling (h : Fractional W a b) (hab : a < b) (hw : W b ≤ W a) :
    AntitoneOn W (Icc a b) := by
  exact h.direction.resolve_right fun hm ↦
    hw.not_gt (hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab)

theorem Fractional.integral_mid (h : Fractional W a b) (hf : Continuous W)
    (hab : a < b) (hw : W b ≤ W a) :
    (∫ z in a..b, W z) ≤ (b - a) * W ((a + b) / 2) := by
  obtain ⟨U, hp, ha, he⟩ := h.bend
  have hm := h.falling hab hw
  have hi (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) :
      mix (1 / 2) (W x) (W y) ≤ W (mix (1 / 2) x y) := by
    have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_left _ (hp _ (mix_within ht hx hy))
    rw [he x hx y hy _ ht]
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    rcases le_total x y with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ha hx hy h))
        (sub_nonpos.mpr (hm hx hy h))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha hy hx h)) (sub_nonneg.mpr (hm hy hx h))
  refine (pair_upper (c := 2 * W ((a + b) / 2)) hf hab.le ?_).trans_eq (by ring)
  intro z hz
  have hu := hi z hz _ (reflect_mem hz)
  rw [show mix (1 / 2) z (a + b - z) = (a + b) / 2 by unfold mix; ring] at hu
  unfold mix at hu
  linarith only [hu]

end ProphetSeparation.Calibration
