module

public import ProphetSeparation.Calibration.TimeSecond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation over one closed rectangle

Both axes admit a chord penalty. Apply the probability bound on
each of the time faces and then interpolate the time coordinate.
The same supporting line is used throughout the rectangle.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Slice

open Set

open intervalIntegral

open Grid Filter
open scoped Topology

variable {D : Drift} {p L : ℝ} {s : Slice}

/-- A rectangle on a single drift and the derivative lower bounds on it. -/
structure Patch (d e : Slice) (u v A B : ℝ) : Prop where
  order : Pair d e
  speed : Straight d.D.G d.L e.L u
  tariff : Straight costCurve d.L e.L v
  timePos : 0 ≤ A
  priorPos : 0 ≤ B
  timeBound : ∀ s : Slice, Pair d s → Pair s e → ∀ σ ∈ Icc (0 : ℝ) 1,
    -A ≤ s.data.adjustedSecond (s.data.alongTime (s.p * u) v) σ
  priorBound : ∀ s : Slice, Pair d s → Pair s e → ∀ σ ∈ Icc (0 : ℝ) 1,
    -B ≤ s.data.adjustedSecond (s.data.alongPrior s.lagData) σ

variable {d e : Slice} {u v A B σ : ℝ}

namespace Patch

variable (H : Patch d e u v A B)
include H

theorem between (hp : p ∈ Icc d.p e.p) (hl : L ∈ Icc d.L e.L) :
    Pair d (Slice.mk d.D p L) ∧ Pair (Slice.mk d.D p L) e := by
  have ht : Earlier (Slice.mk d.D p L) e := ⟨H.order.drift, hp.2, hl.2⟩
  have hv := ht.valid ⟨H.order.left.prob.1.trans hp.1, hp.2.trans H.order.right.prob.2⟩
    ⟨H.order.left.time.1.trans_le hl.1, hl.2.trans H.order.right.time.2⟩ H.order.right
  exact ⟨⟨⟨rfl, hp.1, hl.1⟩, H.order.left, hv⟩, ⟨ht, hv, H.order.right⟩⟩

theorem along_prior (hl : L ∈ Icc d.L e.L) (hs : σ ∈ Icc (0 : ℝ) 1) :
    Curvature (fun z ↦ (Slice.mk d.D z L).adjustedPrice σ) d.p e.p B := by
  refine ⟨?_, H.priorPos, ?_⟩
  · intro p hp
    exact (prior_price_cont (H.between hp hl).1.right σ).mono
      fun _ hz ↦ H.order.left.prob.1.trans hz.1
  intro p hp
  have hv : ∀ᶠ y in 𝓝 p, (Slice.mk d.D y L).Valid := by
    filter_upwards [Icc_mem_nhds hp.1 hp.2] with y hy using (H.between hy hl).1.right
  have he := prior_second hv (H.order.left.prob.1.trans_lt hp.1)
  obtain ⟨r, hr⟩ := he.formula σ
  have ht := H.between (show p ∈ Icc d.p e.p from ⟨hp.1.le, hp.2.le⟩) hl
  exact ⟨r, _, hr, H.priorBound _ ht.1 ht.2 σ hs⟩

theorem along_time (hp : p ∈ Icc d.p e.p) (hs : σ ∈ Icc (0 : ℝ) 1) :
    Curvature (fun z ↦ (Slice.mk d.D p z).adjustedPrice σ) d.L e.L A := by
  refine ⟨?_, H.timePos, ?_⟩
  · intro L hl
    exact (time_price_cont (H.between hp hl).1.right σ).mono
      fun _ hz ↦ H.order.left.time.1.le.trans hz.1
  intro L hl
  have hv : ∀ᶠ y in 𝓝 L, (Slice.mk d.D p y).Valid := by
    filter_upwards [Icc_mem_nhds hl.1 hl.2] with y hy using (H.between hp hy).1.right
  have hu : ∀ᶠ y in 𝓝 L, HasDerivAt d.D.G u y := by
    filter_upwards [Ioo_mem_nhds hl.1 hl.2] with y hy using H.speed.deriv hy
  have he := time_second hv hu (H.tariff.deriv hl)
  obtain ⟨r, hr⟩ := he.formula σ
  have ht := H.between hp (show L ∈ Icc d.L e.L from ⟨hl.1.le, hl.2.le⟩)
  exact ⟨r, _, hr, H.timeBound _ ht.1 ht.2 σ hs⟩

theorem interpolate {h : ℝ} (hp : p ∈ Icc d.p e.p) (hl : L ∈ Icc d.L e.L)
    (hs : σ ∈ Icc (0 : ℝ) 1)
    (hsw : d.adjustedPrice σ ≤ h) (hne : e.adjustedPrice σ ≤ h)
    (hnw : (Slice.mk d.D e.p d.L).adjustedPrice σ ≤ h)
    (hse : (Slice.mk d.D d.p e.L).adjustedPrice σ ≤ h) :
    (Slice.mk d.D p L).adjustedPrice σ ≤ h + B * (e.p - d.p)^2 / 8 + A * (e.L - d.L)^2 / 8 := by
  have hne' : (Slice.mk d.D e.p e.L).adjustedPrice σ ≤ h := by
    rw [H.order.drift]
    exact hne
  exact (H.along_time hp hs).bound
    ((H.along_prior (left_mem_Icc.mpr H.order.time) hs).bound hsw hnw hp)
    ((H.along_prior (right_mem_Icc.mpr H.order.time) hs).bound hse hne' hp) hl

end Patch

end ProphetSeparation.Calibration.Slice
