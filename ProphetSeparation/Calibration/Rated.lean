module

public import ProphetSeparation.Calibration.Blend
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sufficient conditions on a column schedule

For larger crossings the column fee must dominate every applicable
part of the signed bound. For short crossings only the base fee and
an upper bound on the uncorrected small price are needed.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

/-- Integrated statement to be passed to the common-price comparison. -/
def Settled (s t : Slice) (A W : ℝ → ℝ) (P : ℕ → ℝ → ℝ) : Prop :=
  t.Q A + areaTo (fun z ↦ base W z * s.deficit t z) 1 ≤ blend (s.deficit t) P s.rank

/-- Column tests on a retained rectangle, including the fee for each relevant interval. -/
def Rated (s t : Slice) (C W : ℝ → ℝ) (P : ℕ → ℝ → ℝ) : Prop :=
  ∃ u e : ℝ, t.price C s.c ≤ s.Q C + t.beta s.c * s.linear t C u e ∧
    ∀ i < 128, ∃ f : ℝ, 0 ≤ f ∧ s.Q C + budget * f ≤ P i s.rank ∧
      ∀ z ∈ band i, (z < s.L → s.inside t C W u e z ≤ f) ∧
        (s.L < z → z < t.L → s.middle W z ≤ f) ∧ (t.L < z → base W z ≤ f)

/-- Prices and their pointwise correction between two clocks. -/
structure Weights (s t : Slice) (C W A : ℝ → ℝ) : Prop where
  cont : Continuous C
  anti : AntitoneOn C (Icc 0 1)
  ratio : Continuous W
  pos : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ W z
  actual : Tariff A
  correction : ∀ z ∈ Icc (0 : ℝ) 1, C z - A z = W z * s.deficit t z

variable {s t : Slice} {C A W : ℝ → ℝ} {P : ℕ → ℝ → ℝ}

namespace Shift

variable (H : Shift s t)
include H

theorem saving : Saving (s.deficit t) := ⟨s.deficit_cont t, fun _ ↦ H.deficit_nonneg, H.total⟩

theorem settle (hw : s.Weights t C W A) (hr : s.Rated t C W P) :
    s.Settled t A W P := by
  obtain ⟨u, e, hl, hf⟩ := hr
  choose! f h₀ hp hcol using hf
  refine le_trans (H.invoice hw.cont hw.ratio hw.actual.cont hw.pos hw.actual.nonneg
    hw.correction hl (bill_integrable (s.deficit_cont t) f) ?_ ?_ ?_) (H.saving.pays h₀ hp)
  · intro z hz
    have hx : z ∈ Ioc (0 : ℝ) 1 := ⟨hz.1, hz.2.le.trans H.nom.time.2⟩
    exact bill_le_of_columns hx (H.deficit_nonneg ⟨hx.1.le, hx.2⟩)
      fun i hi h ↦ (hcol i hi z h).1 hz.2
  · intro z hz
    have hx : z ∈ Ioc (0 : ℝ) 1 := ⟨H.nom.time.1.trans hz.1, hz.2.le.trans H.act.time.2⟩
    exact bill_le_of_columns hx (H.deficit_nonneg ⟨hx.1.le, hx.2⟩)
      fun i hi h ↦ (hcol i hi z h).2.1 hz.1 hz.2
  · intro z hz
    have hx : z ∈ Ioc (0 : ℝ) 1 := ⟨H.act.time.1.trans hz.1, hz.2.le⟩
    exact bill_le_of_columns hx (H.deficit_nonneg ⟨hx.1.le, hx.2⟩)
      fun i hi h ↦ (hcol i hi z h).2.2 hz.1

theorem short_score (hs : s.L ≤ 1 / 32) (ht : s.D.T (1 / 32) < 1) :
    s.w ≤ 1 / 32 / (1 - s.D.T (1 / 32)) := by
  have ha : 1 - s.D.T (1 / 32) ≤ s.a :=
    sub_le_sub_left ((mul_le_of_le_one_left (s.D.T_nonneg _) H.nom.prob.2).trans
      (s.D.T_mono hs)) _
  have hi : (∫ z in (0 : ℝ)..s.L, s.h z) ≤ ∫ _ in (0 : ℝ)..s.L, (1 - s.D.T (1 / 32))⁻¹ := by
    refine integral_mono_on H.nom.time.1.le (H.nom.h_cont.intervalIntegrable _ _)
      intervalIntegrable_const ?_
    intro z hz
    refine (H.nom.h_anti hz.1).trans ?_
    rw [h, Drift.level, s.D.T_zero, mul_zero, add_zero]
    exact inv_anti₀ (sub_pos.mpr ht) ha
  rw [integral_const, smul_eq_mul, sub_zero] at hi
  rw [div_eq_mul_inv (1 / 32 : ℝ)]
  exact hi.trans (mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (sub_nonneg.mpr ht.le)))

theorem short_price (hw : s.Weights t C W A) (hs : s.L ≤ 1 / 32)
    (ht : s.D.T (1 / 32) < 1) :
    t.Q A ≤ C 0 * (1 / 32 / (1 - s.D.T (1 / 32))) := by
  have h (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : A z ≤ C 0 := by
    have hu := mul_nonneg (hw.pos z hz) (H.deficit_nonneg hz)
    rw [← hw.correction z hz] at hu
    exact (sub_nonneg.mp hu).trans (hw.anti ⟨le_rfl, zero_le_one⟩ hz hz.1)
  have h₀ := (hw.actual.nonneg _ ⟨le_rfl, zero_le_one⟩).trans (h 0 ⟨le_rfl, zero_le_one⟩)
  have hu : areaTo A t.L ≤ ∫ _ in (0 : ℝ)..t.L, C 0 :=
    integral_mono_on H.act.time.1.le (hw.actual.cont.intervalIntegrable _ _) intervalIntegrable_const
      fun z hz ↦ h z ⟨hz.1, hz.2.trans H.act.time.2⟩
  rw [integral_const, smul_eq_mul, sub_zero, mul_comm] at hu
  have he := H.act.L_le_w.trans (H.score.trans_le (H.short_score hs ht))
  exact (sub_le_self (areaTo A t.L) (mul_nonneg (H.act.beta_pos H.act.c_nonneg).le
    (H.act.M_nonneg hw.actual.cont hw.actual.nonneg))).trans
      (hu.trans (mul_le_mul_of_nonneg_left he h₀))

theorem settle_short (hw : s.Weights t C W A) (hs : s.L ≤ 1 / 32)
    (ht : s.D.T (1 / 32) < 1)
    (hp : ∀ i < 128, ∃ f : ℝ, 0 ≤ f ∧ C 0 * (1 / 32 / (1 - s.D.T (1 / 32))) +
      budget * f ≤ P i s.rank ∧ ∀ z ∈ band i, base W z ≤ f) :
    s.Settled t A W P := by
  choose! f h₀ h₁ h₂ using hp
  refine le_trans (add_le_add (H.short_price hw hs ht) ?_) (H.saving.pays h₀ h₁)
  have hc : Continuous (fun z ↦ base W z * s.deficit t z) :=
    (hw.ratio.mul continuous_const).mul (s.deficit_cont t)
  refine integral_mono_on_of_le_Ioo zero_le_one (hc.intervalIntegrable _ _)
    (bill_integrable (s.deficit_cont t) f 0 1) ?_
  intro z hz
  exact bill_le_of_columns ⟨hz.1, hz.2.le⟩ (H.deficit_nonneg ⟨hz.1.le, hz.2.le⟩)
    fun i hi h ↦ h₂ i hi z h

end Shift

end ProphetSeparation.Calibration.Slice
