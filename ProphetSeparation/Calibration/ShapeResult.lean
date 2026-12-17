module

public import ProphetSeparation.Calibration.Refine
import ProphetSeparation.Calibration.ShapeBlock137
import ProphetSeparation.Calibration.ShapeBlock138
import ProphetSeparation.Calibration.ShapeBlock139
import ProphetSeparation.Calibration.ShapeBlock140
import ProphetSeparation.Calibration.ShapeBlock141
import ProphetSeparation.Calibration.ShapeBlock142
import ProphetSeparation.Calibration.ShapeBlock143
import ProphetSeparation.Calibration.ShapeBlock144
import ProphetSeparation.Calibration.ShapeBlock145
import ProphetSeparation.Calibration.ShapeBlock146
import ProphetSeparation.Calibration.ShapeBlock147
import ProphetSeparation.Calibration.ShapeBlock148
import ProphetSeparation.Calibration.ShapeBlock149
import ProphetSeparation.Calibration.ShapeBlock150
import ProphetSeparation.Calibration.ShapeBlock151
import ProphetSeparation.Calibration.ShapeBlock152
import ProphetSeparation.Calibration.ShapeBlock153
import ProphetSeparation.Calibration.ShapeBlock154
import ProphetSeparation.Calibration.ShapeBlock155
import ProphetSeparation.Calibration.ShapeBlock156
import ProphetSeparation.Calibration.ShapeBlock157
import ProphetSeparation.Calibration.ShapeBlock158
import ProphetSeparation.Calibration.ShapeBlock159
import ProphetSeparation.Calibration.ShapeBlock160
import ProphetSeparation.Calibration.ShapeBlock161
import ProphetSeparation.Calibration.ShapeBlock162
import ProphetSeparation.Calibration.ShapeBlock163
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Two normalized survival moments

The first block starts at zero. The last ends just beyond the
logarithm of the largest possible terminal-to-initial ratio.
-/

public noncomputable section

namespace ProphetSeparation.Calibration.Shape

open Clock Set Mass

variable {n : ℕ} {I : Instance n} {w : Selector n} {s : Schedule I w (720 / 1000)}

private theorem all_blocks {k : ℕ} (hl : 137 ≤ k) (hu : k < 164) :
    ClosedBlock heights k := by
  interval_cases k
  · exact close137
  · exact close138
  · exact close139
  · exact close140
  · exact close141
  · exact close142
  · exact close143
  · exact close144
  · exact close145
  · exact close146
  · exact close147
  · exact close148
  · exact close149
  · exact close150
  · exact close151
  · exact close152
  · exact close153
  · exact close154
  · exact close155
  · exact close156
  · exact close157
  · exact close158
  · exact close159
  · exact close160
  · exact close161
  · exact close162
  · exact close163

theorem Profile.k_lt (P : Profile s) : P.k * 128 < 164 := by
  have ht : 25 * S < 7 * growth 1281250000 := by decide +kernel
  have he := (Nat.cast_lt (α := ℝ)).mpr ht
  have hg := growth_le 1281250000
  have hd := P.lower.trans P.upper
  simp only [Nat.cast_mul, Nat.cast_ofNat, val, S] at he hg
  have hu : Real.exp P.k < Real.exp (1281250000 / 1000000000) := by
    linarith only [he, hg, hd]
  linarith only [Real.exp_lt_exp.mp hu]

/-- Kernel-checked bounds for both normalized moments of an initial arc. -/
theorem Profile.moments (P : Profile s) :
    61 / 100 ≤ (∫ x in (0 : ℝ)..1, P.b x) ∧
    (∫ x in (0 : ℝ)..1, (P.b x)⁻¹) ≤ 37 / 20 := by
  have h₀ := mul_nonneg P.k_nonneg (by norm_num : (0 : ℝ) ≤ 128)
  let k := max 137 ⌊P.k * 128⌋₊
  have hl : 137 ≤ k := le_max_left _ _
  have hu : k < 164 := max_lt (by decide) ((Nat.floor_lt h₀).mpr (by
    simpa only [Nat.cast_ofNat] using P.k_lt))
  refine InBlock.sound (k := k) ?_ (all_blocks hl hu)
  constructor
  · unfold left
    split
    · simpa using P.k_nonneg
    · next he =>
      have h : k = ⌊P.k * 128⌋₊ := by unfold k at *; omega
      rw [h]
      linarith only [Nat.floor_le h₀]
  · have hh := Nat.lt_floor_add_one (P.k * 128)
    have h : (⌊P.k * 128⌋₊ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_right _ _)
    linarith only [hh, h]

end ProphetSeparation.Calibration.Shape
