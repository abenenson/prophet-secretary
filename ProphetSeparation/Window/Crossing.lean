module

public import ProphetSeparation.Window.Conditional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A time interval of incompatible actions

With a separated pair of conditional continuation prices, a common
acceptance probability must incur loss on one of the two histories.
Continuity finds a crossing and the variation estimate keeps the
separation on an entire interval.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date Clock
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

/-- Uniform lower bound on the improvement in the competitive ratio. -/
def epsilon : ℝ := 1 / 10^72

/-- Maximum combined cost of a regular seed. -/
def budget : ℝ := 1 / 10^66

/-- Beginning of the interval of comparison. -/
def early : ℝ := 1 / 10^12

/-- Length of the final interval used for insertion. -/
def duration : ℝ := 1 / 10^13

def deadline : ℝ := 1 - duration

/-- Required difference of continuation prices times remaining time. -/
def jump : ℝ := 8 / 10^22

def band := Set.Icc early deadline

theorem jump_pos : 0 < jump := by
  norm_num [jump]

theorem early_le : early ≤ deadline := by
  norm_num [early, deadline, duration]

theorem band_mem {t : ℝ} (ht : t ∈ band) : t ∈ Ico (0 : ℝ) 1 := by
  exact ⟨le_trans (by norm_num [early]) ht.1, ht.2.trans_lt (by norm_num [deadline, duration])⟩

/-- The estimate holds with the remaining time at the reference date. -/
def Varies (A : ℝ → ℝ) : Prop :=
  ∀ s ∈ band, ∀ t ∈ band, (1-s) * |A t - A s| ≤ |t-s|

theorem crossing (A B : ℝ → ℝ) (y : ℝ) (hc : ContinuousOn A band)
    (ha : jump / 2 ≤ (1-early) * (A early - y))
    (hb : jump / 2 ≤ (1-deadline) * (y - B deadline))
    (hg : ∀ t ∈ band, jump ≤ (1-t) * (A t - B t)) :
    ∃ s ∈ band, jump / 2 ≤ (1-s) * (A s - y) ∧ jump / 2 ≤ (1-s) * (y - B s) := by
  let f (t : ℝ) := (1-t) * (A t - y)
  rcases le_total (jump / 2) (f deadline) with hd | hd
  · exact ⟨deadline, ⟨early_le, le_rfl⟩, hd, hb⟩
  have hf : ContinuousOn f band :=
    (continuousOn_const.sub continuousOn_id).mul (hc.sub continuousOn_const)
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' early_le hf ⟨hd, ha⟩
  refine ⟨s, hs, he.ge, ?_⟩
  unfold f at he
  linarith [hg s hs]

private theorem adjacent (s : ℝ) (hs : s ∈ band) :
    ∃ u v, u ∈ band ∧ v ∈ band ∧ v - u = jump / 16 ∧
      ∀ t ∈ Icc u v, |t-s| ≤ jump / 16 := by
  have h : early + jump/8 ≤ deadline := by norm_num [early, jump, deadline, duration]
  obtain ⟨hl, hr⟩ := hs
  have hp := jump_pos
  rcases le_total (s + jump / 16) deadline with he | he
  · refine ⟨s, s + jump / 16, ⟨hl, hr⟩, ⟨by linarith, he⟩, by ring, ?_⟩
    rintro t ⟨ht, ht'⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith
  · refine ⟨s - jump / 16, s, ⟨by linarith, by linarith⟩, ⟨hl, hr⟩, by ring, ?_⟩
    rintro t ⟨ht, ht'⟩
    rw [abs_of_nonpos (sub_nonpos.mpr ht')]
    linarith

theorem overlap (A B : ℝ → ℝ) (y : ℝ) (hc : ContinuousOn A band)
    (hA : Varies A) (hB : Varies B)
    (ha : jump / 2 ≤ (1-early) * (A early - y))
    (hb : jump / 2 ≤ (1-deadline) * (y - B deadline))
    (hg : ∀ t ∈ band, jump ≤ (1-t) * (A t - B t)) :
    ∃ u v, u ∈ band ∧ v ∈ band ∧ v - u = jump / 16 ∧
      ∀ t ∈ Icc u v, jump/4 ≤ A t - y ∧ jump/4 ≤ y - B t := by
  obtain ⟨s, hs, h₁, h₂⟩ := crossing A B y hc ha hb hg
  obtain ⟨u, v, hu, hv, he, h⟩ := adjacent s hs
  refine ⟨u, v, hu, hv, he, fun t ht ↦ ?_⟩
  have ht' : t ∈ band := ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
  have hp := sub_pos.mpr (band_mem hs).2
  have hj := mul_nonneg (band_mem hs).1 jump_pos.le
  constructor
  · have hm := (mul_le_mul_of_nonneg_left (neg_le_abs (A t - A s)) hp.le).trans
      ((hA s hs t ht').trans (h t ht))
    apply le_of_mul_le_mul_left _ hp
    linarith [jump_pos]
  · have hm := (mul_le_mul_of_nonneg_left (le_abs_self (B t - B s)) hp.le).trans
      ((hB s hs t ht').trans (h t ht))
    apply le_of_mul_le_mul_left _ hp
    linarith [jump_pos]

end ProphetSeparation.Window
