module

public import ProphetSeparation.SignCert.Sound
import ProphetSeparation.SignCert.Replay

/-!
# The depletion sign lemma

`ProphetSeparation.SignCert.sign` applies the closed-box certificate after conditioning
on the sure date. The hypothesis on the weight is local to the interval of integration.
-/

namespace ProphetSeparation.SignCert

/-- Under the two price restrictions and the bounds on the survival weight, vanishing
of both stationary integrals forces the depletion integral to be strictly negative. -/
public theorem sign : Sign :=
  Checker.sign_of_check Checker.certificate Checker.certificate_ok

open Real

/-- The sign criterion with the price restrictions, survival bounds and
stationarity equations explicit. The weight need only be measurable almost
everywhere on the integration interval. -/
public theorem depletion_neg {P A B : ℝ} {W : ℝ → ℝ}
    (mass : P ∈ Set.Ioc (0 : ℝ) (7 / 2))
    (sure : A ∈ Set.Ioc (0 : ℝ) (724 / 1000))
    (stream : B ∈ Set.Ioc (0 : ℝ) 1)
    (upper : 1000 * SignCert.F P A ≤ 724 * SignCert.E P A)
    (lower : 38 * SignCert.F P 1 ≤ 1000 * SignCert.F P A * SignCert.E P 1)
    (meas : AEMeasurable W (MeasureTheory.volume.restrict (Set.Ioc 0 1)))
    (initial : ∀ x ∈ Set.Icc 0 B, W x = 1)
    (middle : ∀ x ∈ Set.Ioc B (SignCert.D P A B), W x ∈ Set.Icc 1 (exp (P * (x - B))))
    (tail : ∀ x ∈ Set.Ioc (SignCert.D P A B) 1,
      W x ∈ Set.Icc (SignCert.E P (x - SignCert.D P A B)) (exp (P * (SignCert.D P A B - B))))
    (first : (∫ x in (0 : ℝ)..1, W x * c₁ P A B x) = 0)
    (second : (∫ x in (0 : ℝ)..1, W x * c₂ P A B x) = 0) :
    (∫ x in (0 : ℝ)..1, W x * jRow P A B x) < 0 :=
  sign ⟨mass, sure, stream, upper, lower⟩ ⟨meas, initial, middle, tail⟩ first second

end ProphetSeparation.SignCert
