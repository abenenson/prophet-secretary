module

public import ProphetSeparation.Calibration.Debit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvature in prior probability

Probability changes at unit speed and the tariff primitive is
constant. The second derivatives of all three moments use the
second power of the time lag.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

open Grid Filter
open scoped Topology

variable {D : Drift} {p L : ℝ} {s : Slice}

theorem prior_second (hv : ∀ᶠ y in 𝓝 p, (mk D y L).Valid) (hp : 0 < p) :
    Direction (fun y ↦ mk D y L) p ((mk D p L).data.alongPrior (mk D p L).lagData) := by
  have H := hv.self_of_nhds
  have hw : Twice (fun y ↦ (mk D y L).w) ((mk D p L).moment false 2 1)
      (2 * (mk D p L).moment false 3 2) p := by
    apply Twice.of_formula (g := fun y ↦ (mk D y L).moment false 2 1) _ rfl
    · simpa only [Nat.cast_ofNat] using! prior_deriv H hp false 2 1
    filter_upwards [hv, Ioi_mem_nhds hp] with y hy hz using prior_w hy hz
  refine ⟨H, hw, ?_, ?_, ?_, ?_, ⟨0, Twice.const (areaTo costCurve L) p⟩⟩
  · refine Twice.of_formula (g := fun y ↦ 2 * (mk D y L).moment false 3 1) ?_ rfl ?_
    · filter_upwards [hv, Ioi_mem_nhds hp] with y hy hz using prior_J hy hz
    change HasDerivAt _ (6 * (mk D p L).moment false 4 2) p
    convert (prior_deriv H hp false 3 1).const_mul 2 using 1
    norm_num
    ring
  · refine Twice.of_formula (g := fun y ↦ 2 * (mk D y L).moment true 3 1) ?_ rfl ?_
    · filter_upwards [hv, Ioi_mem_nhds hp] with y hy hz using prior_M hy hz
    change HasDerivAt _ (6 * (mk D p L).moment true 4 2) p
    convert (prior_deriv H hp true 3 1).const_mul 2 using 1
    norm_num
    ring
  · change Twice (fun y ↦ y * D.G L) (D.G L) 0 p
    apply ((Twice.id p).mul (Twice.const (D.G L) p)).congr <;> ring
  · have hr := ((Twice.const 1 p).sub (Twice.id p)).mul hw
    refine ⟨_, hr.congr rfl ?_⟩
    change _ = 2 * ((1 - p) * (mk D p L).moment false 3 2 - (mk D p L).moment false 2 1)
    ring

theorem adjusted_cont {f : ℝ → Slice} {x : ℝ} {S : Set ℝ}
    (H : (f x).Valid) (σ : ℝ)
    (hw : ContinuousWithinAt (fun z ↦ (f z).w) S x)
    (hj : ContinuousWithinAt (fun z ↦ (f z).J) S x)
    (hm : ContinuousWithinAt (fun z ↦ (f z).M costCurve) S x)
    (hc : ContinuousWithinAt (fun z ↦ (f z).c) S x)
    (hp : ContinuousWithinAt (fun z ↦ (f z).p) S x)
    (hl : ContinuousWithinAt (fun z ↦ (f z).L) S x) :
    ContinuousWithinAt (fun y ↦ (f y).adjustedPrice σ) S x := by
  have ha := (continuousWithinAt_const (b := (1 : ℝ))).div hw H.w_pos.ne'
  have hb := (ha.add hc).div ((continuousWithinAt_const (b := (1 : ℝ))).add (hc.mul hj)) H.B_pos.ne'
  exact (((areaTo_cont cost_cont).continuousAt.comp_continuousWithinAt hl).sub (hb.mul hm)).sub
    (continuousWithinAt_const.mul ((continuousWithinAt_const.sub hp).mul hw))

theorem prior_price_cont (H : (mk D p L).Valid) (σ : ℝ) :
    ContinuousWithinAt (fun y ↦ (mk D y L).adjustedPrice σ) (Ici 0) p := by
  refine adjusted_cont (f := fun y ↦ mk D y L) H σ ?_ ?_ ?_
    (continuousWithinAt_id.mul continuousWithinAt_const) continuousWithinAt_id continuousWithinAt_const
  · simpa only [moment_w] using! prior_cont H false 1 0
  · simpa only [moment_J] using! prior_cont H false 2 0
  · simpa only [moment_M] using! prior_cont H true 2 0

end ProphetSeparation.Calibration.Slice
