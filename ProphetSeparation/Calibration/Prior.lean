module

public import ProphetSeparation.Calibration.Shooting
public import ProphetSeparation.Calibration.Residual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A constant-mass comparison at an actual crossing

Keep the terminal survival of the true trajectory at the crossing.
If at least p probability remains active all the way there, the
constant-mass arc starts higher and meets the score no earlier.
No auxiliary shooting problem for the remaining knots is needed.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Clock

variable {n : ℕ} {I : Instance n} {w : Selector n} {s : Schedule I w (720 / 1000)}
    {i : Fin n} {p t z : ℝ}

/-- Mass p stays active up to coordinate t. -/
structure Prior (s : Schedule I w (720 / 1000)) (i : Fin n) (p t : ℝ) : Prop where
  mass : 0 ≤ p
  time : 0 ≤ t
  bound : ∀ x y, 0 ≤ x → x ≤ y → y ≤ t →
    p * (timeAt s y - timeAt s x) ≤ alive s i y - alive s i x

/-- Initial survival of the constant-mass comparison at the same terminal survival. -/
def seed (s : Schedule I w (720 / 1000)) (i : Fin n) (p t : ℝ) :=
  (actual s).start p (alive s i t) (own s i t)

theorem alive_floor (s : Schedule I w (720 / 1000)) (i : Fin n) (z : ℝ) :
    7 / 25 ≤ alive s i z :=
  (show (7 : ℝ) / 25 = 1 - 720 / 1000 by norm_num).trans_le
    (s.lower i _ (timeAt_nonneg s z))

theorem alive_cont (s : Schedule I w (720 / 1000)) (i : Fin n) :
    ContinuousOn (alive s i) (Ici 0) :=
  (survival_continuous I s.x i).comp_continuousOn (timeAt_cont s)

theorem own_strict (s : Schedule I w (720 / 1000)) (i : Fin n) :
    StrictMonoOn (own s i) (Ici 0) := by
  intro x hx y hy h
  exact div_lt_div_of_pos_right (s.area_strict i (timeAt_nonneg s x) (timeAt_nonneg s y)
    (timeAt_strict s hx hy h)) (by norm_num)

theorem own_sub (s : Schedule I w (720 / 1000)) (i : Fin n) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    own s i y - own s i x = ∫ u in x..y, (alive s i u)⁻¹ := by
  have ht : Icc x y ⊆ Ici (0 : ℝ) := fun _ hu ↦ hx.trans hu.1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy ((own_cont s i).mono ht)
    (fun z hz ↦ own_deriv s i (hx.trans_lt hz.1))
    ((((alive_cont s i).mono ht).inv₀ fun z _ ↦ (alive_pos s i z).ne').intervalIntegrable_of_Icc
      hy)).symm

namespace Prior

variable (H : Prior s i p t) {x y a : ℝ}

include H

theorem restrict (hz : 0 ≤ z) (ht : z ≤ t) : Prior s i p z :=
  ⟨H.mass, hz, fun x y hx hxy hy ↦ H.bound x y hx hxy (hy.trans ht)⟩

theorem reduce {q : ℝ} (hq : 0 ≤ q) (h : q ≤ p) : Prior s i q t :=
  ⟨hq, H.time, fun x y hx hxy hy ↦
    (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr
      ((timeAt_strict s).monotoneOn hx (hx.trans hxy) hxy))).trans (H.bound x y hx hxy hy)⟩

theorem score : 0 ≤ own s i t := H.time.trans (coord_le_own s i H.time)

theorem pos : 0 < seed s i p t :=
  (actual s).start_pos H.mass (alive_pos s i t) H.score

theorem terminal :
    (actual s).terminal p (seed s i p t) (own s i t) = alive s i t :=
  (actual s).terminal_start H.mass (alive_pos s i t) H.score

theorem compare (ha : 0 < a) (hx : 0 ≤ x) (hy : x ≤ y)
    (h : ∀ z ∈ Icc x y, (actual s).level p a z ≤ alive s i z) :
    own s i y - own s i x ≤ (actual s).run p a y - (actual s).run p a x := by
  rw [own_sub s i hx hy, (actual s).run_sub H.mass ha]
  have hc := ((alive_cont s i).inv₀ fun z _ ↦ (alive_pos s i z).ne').mono
    (show Icc x y ⊆ Ici (0 : ℝ) from fun _ hu ↦ hx.trans hu.1)
  exact intervalIntegral.integral_mono_on hy (hc.intervalIntegrable_of_Icc hy)
    (((actual s).inv_cont H.mass ha).intervalIntegrable _ _)
    fun z hz ↦ inv_anti₀ ((actual s).level_pos H.mass ha z) (h z hz)

theorem dominates (ha : 0 < a) (hz : 0 ≤ z)
    (h : ∀ u ∈ Icc (0 : ℝ) z, alive s i u ≤ (actual s).level p a u) :
    (actual s).run p a z ≤ own s i z := by
  have hc := ((alive_cont s i).inv₀ fun u _ ↦ (alive_pos s i u).ne').mono
    (show Icc (0 : ℝ) z ⊆ Ici 0 from Icc_subset_Ici_self)
  rw [← sub_zero (own s i z), ← own_zero s i, own_sub s i le_rfl hz]
  exact intervalIntegral.integral_mono_on hz (((actual s).inv_cont H.mass ha).intervalIntegrable _ _)
    (hc.intervalIntegrable_of_Icc hz) fun u hu ↦ inv_anti₀ (alive_pos s i u) (h u hu)

theorem seed_lower : alive s i 0 ≤ seed s i p t := by
  have ha := alive_pos s i 0
  have he (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) :
      (actual s).level p (alive s i 0) x ≤ alive s i x := by
    have h := H.bound 0 x le_rfl hx.1 hx.2
    rw [timeAt_zero, sub_zero] at h
    exact add_le_of_le_sub_left h
  have hr := H.compare ha le_rfl H.time he
  rw [own_zero, (actual s).run_zero, sub_zero, sub_zero] at hr
  have hm : (actual s).meet p (alive s i 0) (own s i t) ≤ t := by
    apply ((actual s).run_strict H.mass ha).le_iff_le.mp
    rwa [(actual s).run_meet H.mass ha]
  exact ((actual s).le_start_iff H.mass (alive_pos s i t) H.score ha).mpr
    (((actual s).level_mono H.mass _ hm).trans (he t ⟨H.time, le_rfl⟩))

theorem seed_floor : 7 / 25 ≤ seed s i p t :=
  (alive_floor s i 0).trans H.seed_lower

theorem meet_ge : t ≤ (actual s).meet p (seed s i p t) (own s i t) := by
  let L := (actual s).meet p (seed s i p t) (own s i t)
  have hL : 0 ≤ L := (actual s).meet_nonneg H.mass H.pos H.score
  by_contra! h
  have ht : (actual s).level p (seed s i p t) L = alive s i t := H.terminal
  have he := ((actual s).level_mono H.mass (seed s i p t) h.le)
  have hb : (actual s).run p (seed s i p t) L ≤ own s i L := by
    apply H.dominates H.pos hL
    intro x hx
    have h₀ := H.bound x t hx.1 (hx.2.trans h.le) le_rfl
    have hu := ht.ge.trans he
    change alive s i t ≤ seed s i p t + p * timeAt s t at hu
    change _ ≤ seed s i p t + p * timeAt s x
    linarith only [hu, h₀]
  have hr : (actual s).run p (seed s i p t) L = own s i t :=
    (actual s).run_meet H.mass H.pos _
  exact (own_strict s i hL H.time h).not_ge (hr.symm.trans_le hb)

/-- At every earlier mass coordinate the comparison score is smaller.
The survival difference changes sign at most once. -/
theorem run_le (hz : 0 ≤ z) (ht : z ≤ t) :
    (actual s).run p (seed s i p t) z ≤ own s i z := by
  by_cases hd : ∀ u ∈ Icc (0 : ℝ) z, alive s i u ≤ (actual s).level p (seed s i p t) u
  · exact H.dominates H.pos hz hd
  push Not at hd
  obtain ⟨x, hx, h⟩ := hd
  have hu := ((actual s).run_strict H.mass H.pos).monotone H.meet_ge
  rw [(actual s).run_meet H.mass H.pos] at hu
  have hc : ∀ y ∈ Icc z t, (actual s).level p (seed s i p t) y ≤ alive s i y := by
    intro y hy
    have h₀ := H.bound x y hx.1 (hx.2.trans hy.1) hy.2
    change seed s i p t + p * timeAt s x < _ at h
    change seed s i p t + p * timeAt s y ≤ _
    linarith only [h₀, h]
  linarith only [hu, H.compare H.pos hz ht hc]

end Prior

end ProphetSeparation.Calibration
