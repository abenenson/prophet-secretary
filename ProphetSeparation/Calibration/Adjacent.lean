module

public import ProphetSeparation.Calibration.Prior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Telescoping the comparison between adjacent scores

Moving a crossing to a larger score while keeping the same prior mass
raises the comparison's initial survival. Hence its extra reward over
the actual trajectory is increasing in the crossing. This pays for
all later knots without differentiating their trajectories.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Clock

variable {n : ℕ} {I : Instance n} {w : Selector n} {s : Schedule I w (720 / 1000)}
    {i : Fin n} {p t z : ℝ}

/-- The unweighted score excess on the comparison arc. -/
def boosted (s : Schedule I w (720 / 1000)) (i : Fin n) (p t z : ℝ) :=
  max (own s i t - (actual s).run p (seed s i p t) z) 0

/-- Extra excess of the comparison over the actual trajectory. -/
def gap (s : Schedule I w (720 / 1000)) (i : Fin n) (p t z : ℝ) :=
  boosted s i p t z - max (own s i t - own s i z) 0

namespace Prior

variable (H : Prior s i p t) {u : ℝ}

include H

/-- The comparison can be shifted from u to its delayed crossing.
Concavity of elapsed time bounds survival throughout the shift. -/
theorem seed_mono (hu : 0 ≤ u) (hut : u ≤ t) : seed s i p u ≤ seed s i p t := by
  have H₀ := H.restrict hu hut
  let a := seed s i p u
  let L := (actual s).meet p a (own s i u)
  let d := L - u
  have ha : 0 < a := H₀.pos
  have hd : 0 ≤ d := sub_nonneg.mpr H₀.meet_ge
  have he : u + d = L := add_sub_cancel _ _
  have hs (x : ℝ) (hx : x ∈ Icc u t) : (actual s).level p a (x + d) ≤ alive s i x := by
    have h₀ := H.bound u x hu hx.1 hx.2
    have h₁ := mul_le_mul_of_nonneg_left ((actual s).shift hu hx.1 hd) H.mass
    rw [he] at h₁
    have h₂ : a + p * timeAt s L = alive s i u := H₀.terminal
    change p * (timeAt s (x + d) - timeAt s L) ≤ p * (timeAt s x - timeAt s u) at h₁
    change a + p * timeAt s (x + d) ≤ _
    linarith only [h₀, h₁, h₂]
  have hc : own s i t - own s i u ≤
      (actual s).run p a (t + d) - (actual s).run p a (u + d) := by
    rw [own_sub s i hu hut, (actual s).run_sub H.mass ha, ← intervalIntegral.integral_comp_add_right]
    have hl := ((alive_cont s i).inv₀ fun z _ ↦ (alive_pos s i z).ne').mono
      (show Icc u t ⊆ Ici (0 : ℝ) from fun _ hz ↦ hu.trans hz.1)
    have hr := ((actual s).inv_cont H.mass ha).comp (continuous_id.add (continuous_const (y := d)))
    exact intervalIntegral.integral_mono_on hut (hl.intervalIntegrable_of_Icc hut)
      (hr.intervalIntegrable _ _) fun x hx ↦ inv_anti₀ ((actual s).level_pos H.mass ha _) (hs x hx)
  have hm : (actual s).meet p a (own s i t) ≤ t + d := by
    rw [he, show (actual s).run p a L = own s i u from (actual s).run_meet H.mass ha _] at hc
    apply ((actual s).run_strict H.mass ha).le_iff_le.mp
    rw [(actual s).run_meet H.mass ha]
    exact (sub_le_sub_iff_right _).mp hc
  exact ((actual s).le_start_iff H.mass (alive_pos s i t) H.score ha).mpr
    (((actual s).level_mono H.mass a hm).trans (hs t ⟨hut, le_rfl⟩))

theorem gap_nonneg (hz : 0 ≤ z) : 0 ≤ gap s i p t z := by
  unfold gap boosted
  apply sub_nonneg.mpr
  rcases le_total z t with ht | ht
  · exact max_le_max (sub_le_sub_left (H.run_le hz ht) _) le_rfl
  rw [max_eq_right (sub_nonpos.mpr ((own_strict s i).monotoneOn H.time hz ht))]
  exact le_max_right _ _

theorem gap_mono (hu : 0 ≤ u) (hut : u ≤ t) (hz : 0 ≤ z) :
    gap s i p u z ≤ gap s i p t z := by
  have H₀ := H.restrict hu hut
  have hs := H.seed_mono hu hut
  have ho := (own_strict s i).monotoneOn hu H.time hut
  have hr : (actual s).run p (seed s i p t) z ≤ (actual s).run p (seed s i p u) z := by
    refine intervalIntegral.integral_mono_on hz (((actual s).inv_cont H.mass H.pos).intervalIntegrable _ _)
      (((actual s).inv_cont H.mass H₀.pos).intervalIntegrable _ _) ?_
    intro x _
    exact inv_anti₀ ((actual s).level_pos H.mass H₀.pos x) (add_le_add_left hs _)
  unfold gap boosted
  rcases le_total z t with ht | ht
  · have h₁ := (own_strict s i).monotoneOn hz H.time ht
    have h₂ := H.run_le hz ht
    rw [max_eq_left (sub_nonneg.mpr h₁), max_eq_left (sub_nonneg.mpr (h₂.trans h₁))]
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith only [hr, le_max_left (own s i u - own s i z) 0]
    · linarith only [h₂, le_max_right (own s i u - own s i z) 0]
  · have h := (own_strict s i).monotoneOn H.time hz ht
    rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr (ho.trans h))]
    exact sub_le_sub (max_le_max (sub_le_sub ho hr) le_rfl) le_rfl

end Prior

end ProphetSeparation.Calibration
