module

public import ProphetSeparation.Calibration.Signed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating a column fee over the clock deficit

A single integrable majorant suffices. The two breakpoints can fall
strictly inside a column, so the comparisons use open intervals.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice.Shift

open Set

open intervalIntegral

open MeasureTheory

variable {C W A F : ℝ → ℝ} {u e : ℝ}
variable {s t : Slice} {x y : ℝ}

variable (H : Shift s t)
include H

theorem split_bill {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hf : ∀ x y, IntervalIntegrable F volume x y)
    (h₁ : ∀ z ∈ Ioo (0 : ℝ) s.L, a z - b z + c z ≤ F z)
    (h₂ : ∀ z ∈ Ioo s.L t.L, a z - b z ≤ F z)
    (h₃ : ∀ z ∈ Ioo t.L 1, a z ≤ F z) :
    areaTo a 1 - areaTo b t.L + areaTo c s.L ≤ areaTo F 1 := by
  have hab : Continuous (fun z ↦ a z - b z) := ha.sub hb
  have hi := integral_mono_on_of_le_Ioo H.nom.time.1.le
    (f := fun z ↦ a z - b z + c z) ((hab.add hc).intervalIntegrable _ _) (hf _ _) h₁
  have hm := integral_mono_on_of_le_Ioo H.order (f := fun z ↦ a z - b z)
    (hab.intervalIntegrable _ _) (hf _ _) h₂
  have ho := integral_mono_on_of_le_Ioo H.act.time.2 (ha.intervalIntegrable _ _) (hf _ _) h₃
  rw [integral_add (hab.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)] at hi
  rw [integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)] at hm
  have hu := add_le_add (add_le_add hi hm) ho
  rw [integral_add_adjacent_intervals (hf _ _) (hf _ _),
    integral_add_adjacent_intervals (hf _ _) (hf _ _)] at hu
  rw [← areaTo_sub ha s.L t.L, ← areaTo_sub hb s.L t.L, ← areaTo_sub ha t.L 1] at hu
  unfold areaTo at *
  linarith only [hu]

/-- An integrated fee bound at a fixed score, including the common availability charge. -/
theorem invoice (hc : Continuous C) (hw : Continuous W) (ha : Continuous A)
    (hw₀ : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ W z) (ha₀ : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ A z)
    (he : ∀ z ∈ Icc (0 : ℝ) 1, C z - A z = W z * s.deficit t z)
    (hl : t.price C s.c ≤ s.Q C + t.beta s.c * s.linear t C u e)
    (hf : ∀ x y, IntervalIntegrable F volume x y)
    (h₁ : ∀ z ∈ Ioo (0 : ℝ) s.L, s.inside t C W u e z * s.deficit t z ≤ F z)
    (h₂ : ∀ z ∈ Ioo s.L t.L, s.middle W z * s.deficit t z ≤ F z)
    (h₃ : ∀ z ∈ Ioo t.L 1, base W z * s.deficit t z ≤ F z) :
    t.Q A + areaTo (fun z ↦ base W z * s.deficit t z) 1 ≤ s.Q C + areaTo F 1 := by
  have hd := s.deficit_cont t
  have hₐ : Continuous (fun z ↦ base W z * s.deficit t z) :=
    (hw.mul continuous_const).mul hd
  have hᵦ : Continuous (fun z ↦ W z * t.density s.c z * s.deficit t z) :=
    (hw.mul (H.act.density_cont s.c)).mul hd
  have hγ : Continuous (fun z ↦ t.beta s.c *
      (s.p * areaTo (s.tilted C u e) z * s.deficit t z)) :=
    continuous_const.mul ((continuous_const.mul
      (areaTo_cont (H.nom.tilt_cont hc u e))).mul hd)
  have hu := H.split_bill hₐ hᵦ hγ hf (by
    intro z hz
    have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le.trans H.nom.time.2⟩
    have hi := (mul_le_mul_of_nonneg_right
      (H.initial_le hc (hw₀ z hz') ⟨hz.1.le, hz.2.le⟩ u e) (H.deficit_nonneg hz')).trans (h₁ z hz)
    unfold initial at hi
    linarith only [hi]) (by
    intro z hz
    have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨H.nom.time.1.le.trans hz.1.le, hz.2.le.trans H.act.time.2⟩
    have hi := (mul_le_mul_of_nonneg_right
      (H.middle_le (hw₀ z hz') ⟨hz.1.le, hz.2.le⟩) (H.deficit_nonneg hz')).trans (h₂ z hz)
    linarith only [hi]) h₃
  have hh : t.Q A ≤ t.price A s.c :=
    H.act.price_mono ha ha₀ H.act.c_nonneg H.nom.c_nonneg H.c_le
  simp only [areaTo] at hu
  have hlin := H.linear_eq hc u e
  unfold areaTo at hlin
  rw [intervalIntegral.integral_const_mul, ← hlin, ← H.replace_weight hc ha he] at hu
  unfold areaTo
  linarith only [hu, hl, hh]

end ProphetSeparation.Calibration.Slice.Shift
