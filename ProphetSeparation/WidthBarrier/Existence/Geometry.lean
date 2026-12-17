module

public import ProphetSeparation.WidthBarrier.BaseGame

/-!
# Geometry at the lowest stream price

The two crossing times use remaining time. The stream crossing may be
capped at the horizon, so the strict crossing tests only use times below
one. The three integrals retain the original survival convention at ties.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open Real MeasureTheory Set

/-- Price and survival identities used to reduce the two stationary
equations and the depletion limit to the three sign rows. -/
structure RowGeometry (g : RunningGame) (A B : ℝ) : Prop where
  domain : SignCert.Domain g.rate A B
  a_eq : g.a = SignCert.F g.rate A
  marks : ∀ᵐ c ∂g.Λ, SignCert.v g.rate A B < c
  order : ∀ h ∈ Icc (0:ℝ) 1, g.X h ≤ g.Y h
  sure : ∀ x ∈ Icc (0:ℝ) 1, g.X x < g.a ↔ x < A
  crossX : ∀ h ∈ Ico (0:ℝ) 1, g.X h < SignCert.v g.rate A B ↔ h < SignCert.D g.rate A B
  alone : ∀ h ∈ Icc (0:ℝ) (SignCert.D g.rate A B), g.X h = SignCert.F g.rate h
  crossY : ∀ h ∈ Ico (0:ℝ) 1, g.Y h < SignCert.v g.rate A B ↔ h < B
  pending : ∀ h ∈ Icc (0:ℝ) B,
    h*g.Y h = h*SignCert.F g.rate h + SignCert.E g.rate h *
      ∫ x in (0:ℝ)..min A h, SignCert.F g.rate (A-x)
  sure_eq : (∫ x in (0:ℝ)..A, survives g (1-x) (1-x)) = c_running * SignCert.E g.rate 1
  first_eq : (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
      survives g s t * accept g s t (SignCert.v g.rate A B)) = c_running * SignCert.E g.rate 1
  second_eq : (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
      survives g s t * max (SignCert.v g.rate A B - threshold g s t) 0) =
    (SignCert.v g.rate A B - g.a) * (c_running * SignCert.E g.rate 1)

end ProphetSeparation.WidthBarrier
