module

public import ProphetSeparation.Calibration.LagBounds
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvature bounds on a pricing rectangle

Each interval of length 1/64 lies in a single linear piece of the
nominal speed and tariff. Their differences give the needed derivatives.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Box Slice

/-- Locations and validity of the four corners, in the order used by the checker. -/
structure Frame (d e b c : Vertex) : Prop where
  sw : d.Ready
  ne : e.Ready
  nw : b.Ready
  se : c.Ready
  row : ∃ i < 64, d.z = 2 * i ∧ e.z = 2 * (i+1)
  step : e.arc.p - d.arc.p = 1 / 64
  top : b.arc = Slice.mk d.arc.D e.arc.p d.arc.L
  bottom : c.arc = Slice.mk d.arc.D d.arc.p e.arc.L

/-- Enclosed negative curvature part, in real units. -/
def bendCost (x : Box) := val (-x.lo).toNat

variable {d e b c : Vertex} {s : Slice} {x : Box} {r : ℝ}

theorem lower_bend (h : x.Fits r) (ho : x.ok = true) : -bendCost x ≤ r := by
  have ht := value_mono (show -x.lo ≤ ((-x.lo).toNat : ℤ) by omega)
  rw [value_neg, value_nat] at ht
  exact (neg_le.mp ht).trans (h ho).1

theorem bend_paid (x : Box) : bendCost x * (1 / 64) ^ 2 / 8 ≤ val (penalty x) := by
  have h := up_val (-x.lo).toNat (show 0 < 32768 by decide)
  rw [Nat.cast_ofNat] at h
  refine le_trans (le_of_eq ?_) h
  unfold bendCost
  ring

theorem unit_fit (hr : r ∈ Icc (0 : ℝ) 1) : (span 0 scale).Fits r :=
  span_fits (by rw [val_scale, show val 0 = 0 by simp [val]]; exact hr)

namespace Frame

variable (H : Frame d e b c)
include H

theorem dt : e.arc.L - d.arc.L = 1 / 64 := by
  obtain ⟨i, _, h, k⟩ := H.row
  change mark e.z - mark d.z = _
  rw [h, k]
  simp only [mark, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem pair : Pair d.arc e.arc :=
  ⟨⟨rfl, sub_nonneg.mp (by rw [H.step]; norm_num), sub_nonneg.mp (by rw [H.dt]; norm_num)⟩, H.sw.valid, H.ne.valid⟩

theorem segment (f : ℕ → ℚ) : Straight (curve f) d.arc.L e.arc.L
    ((curve f e.arc.L - curve f d.arc.L) * 64) := by
  obtain ⟨i, hi, hd, he⟩ := H.row
  have hl : tick (i / 2) ≤ d.arc.L := by
    change tick _ ≤ mark d.z
    rw [hd]
    have hh : 4 * (i / 2) ≤ 2 * i := by omega
    have hh' : (4 : ℝ) * ↑(i / 2 : ℕ) ≤ 2 * (i : ℝ) := by exact_mod_cast hh
    simp only [tick, mark, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hr : e.arc.L ≤ tick (i / 2 + 1) := by
    change mark e.z ≤ tick _
    rw [he]
    have hh : 2 * (i+1) ≤ 4 * (i / 2 + 1) := by omega
    have hh' : (2 : ℝ) * (i + 1) ≤ 4 * (↑(i / 2 : ℕ) + 1) := by exact_mod_cast hh
    simp only [tick, mark, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    linarith
  have hs := (spline_straight (fun i ↦ (f i : ℝ)) (show i / 2 < 32 by omega)).mono hl hr
  have ht := hs _ (left_mem_Icc.mpr H.pair.time) _ (right_mem_Icc.mpr H.pair.time)
  rw [H.dt] at ht
  have hv : (curve f e.arc.L - curve f d.arc.L) * 64 = rise (fun i ↦ (f i : ℝ)) (i / 2) := by
    unfold curve
    linarith only [ht]
  rw [hv]
  exact hs

theorem patch (ht : (timeSecond d.core e.core).ok = true)
    (hp : (priorSecond d.core e.core).ok = true) :
    Patch d.arc e.arc ((e.arc.D.G e.arc.L - d.arc.D.G d.arc.L) * 64)
      ((costCurve e.arc.L - costCurve d.arc.L) * 64)
      (bendCost (timeSecond d.core e.core)) (bendCost (priorSecond d.core e.core)) := by
  refine ⟨H.pair, H.segment qU, H.segment qC, val_nonneg _, val_nonneg _, ?_, ?_⟩
  · intro s L R σ hσ
    have hs := rectangle_bounds H.sw H.ne L R
    have h₁ := (hs.p.mul (H.ne.core.U.sub H.sw.core.U)).mul step_box
    rw [mul_assoc] at h₁
    have h₂ := (H.ne.core.C.sub H.sw.core.C).mul step_box
    exact lower_bend (hs.second (hs.time h₁ h₂) (unit_fit hσ)) ht
  intro s L R σ hσ
  have hs := rectangle_bounds H.sw H.ne L R
  exact lower_bend (hs.second (hs.prior (lag_bounds H.sw H.ne L R)) (unit_fit hσ)) hp

end Frame

end ProphetSeparation.Calibration.Grid
