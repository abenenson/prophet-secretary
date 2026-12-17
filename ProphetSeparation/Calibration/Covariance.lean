module

public import ProphetSeparation.Calibration.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariance of inverse survival with the remaining area

Multiply the two-point inequality by the two inverse survivals.
The reciprocal differences then cancel. Integrating first in one
variable and then the other gives the required variance correction.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Moment

open Set Quadratic Shape intervalIntegral

variable {h b u : ℝ → ℝ}

/-- A bound on the growth of survival from its integral. -/
def Growth (b : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
    b y - b x ≤ 261 / 100 * (∫ z in x..y, b z)

theorem mean_add {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) : mean (fun x ↦ f x + g x) = mean f + mean g :=
  integral_add (int_on hf le_rfl zero_le_one le_rfl) (int_on hg le_rfl zero_le_one le_rfl)

theorem mean_mul (c : ℝ) (f : ℝ → ℝ) : mean (fun x ↦ c * f x) = c * mean f :=
  integral_const_mul c f

private theorem linear (hc : ContinuousOn h (Icc 0 1)) (hu : ContinuousOn u (Icc 0 1))
    (a b c d e : ℝ) (hp : ∀ x ∈ Icc (0 : ℝ) 1,
      0 ≤ a + b * h x + c * h x ^ 2 + d * (h x * u x) + e * (h x ^ 2 * u x)) :
    0 ≤ a + b * mean h + c * mean (fun x ↦ h x ^ 2) + d * mean (fun x ↦ h x * u x) +
      e * mean (fun x ↦ h x ^ 2 * u x) := by
  have hm (f : ℝ → ℝ) (t : ℝ) (hf : ContinuousOn f (Icc 0 1)) :
      ContinuousOn (fun x ↦ t * f x) (Icc 0 1) := continuousOn_const.mul hf
  have h₁ : ContinuousOn (fun x ↦ a + b * h x) (Icc 0 1) :=
    continuousOn_const.add (hm _ b hc)
  have h₂ : ContinuousOn (fun x ↦ a + b * h x + c * h x ^ 2) (Icc 0 1) :=
    h₁.add (hm _ c (hc.pow 2))
  have h₃ : ContinuousOn (fun x ↦ a + b * h x + c * h x ^ 2 + d * (h x * u x)) (Icc 0 1) :=
    h₂.add (hm _ d (hc.mul hu))
  have ht : mean (fun _ ↦ 0) ≤ mean (fun x ↦
      a + b * h x + c * h x ^ 2 + d * (h x * u x) + e * (h x ^ 2 * u x)) :=
    mean_mono continuousOn_const (h₃.add (hm _ e ((hc.pow 2).mul hu))) hp
  rw [mean_const, mean_add h₃ (hm (fun x ↦ h x ^ 2 * u x) e ((hc.pow 2).mul hu)),
    mean_add h₂ (hm (fun x ↦ h x * u x) d (hc.mul hu)),
    mean_add h₁ (hm (fun x ↦ h x ^ 2) c (hc.pow 2)),
    mean_add continuousOn_const (hm h b hc), mean_const] at ht
  simpa only [mean_mul] using ht

theorem Envelope.pair (H : Envelope h) (hc : ContinuousOn b (Icc 0 1))
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, h u * b u = 1) (hg : Growth b)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (h x - h y) ^ 2 ≤ 261 / 100 * (tail b x - tail b y) * h x * h y * (h x - h y) := by
  suffices ho : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, v ≤ w →
      (h v - h w) ^ 2 ≤ 261 / 100 * (tail b v - tail b w) * h v * h w * (h v - h w) by
    rcases le_total x y with h' | h'
    · exact ho x hx y hy h'
    linarith only [ho y hy x hx h']
  intro v hv w hw hvw
  have hp := hg _ hv _ hw hvw
  rw [← tail_sub hc hv.1 hvw hw.2] at hp
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (H.pos v hv).le) (H.pos w hw).le
  have he : (b w - b v) * h v * h w = h v - h w := by
    rw [sub_mul, sub_mul, mul_comm (b v), hi v hv, one_mul,
      mul_comm (b w), mul_assoc, mul_comm (b w), hi w hw, mul_one]
  rw [he] at ht
  rw [sq]
  exact mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (H.anti hv hw hvw))

theorem Envelope.covariance (H : Envelope h) (hc : ContinuousOn b (Icc 0 1))
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, h u * b u = 1) (hg : Growth b) :
    (mean (fun x ↦ h x ^ 2) - mean h ^ 2) / (261 / 100) ≤
      mean h * mean (fun x ↦ h x ^ 2 * tail b x) -
        mean (fun x ↦ h x ^ 2) * mean (fun x ↦ h x * tail b x) := by
  let D : ℝ := 261 / 100
  let j := mean h
  let r := mean (fun x ↦ h x ^ 2)
  let M := mean (fun x ↦ h x * tail b x)
  let N := mean (fun x ↦ h x ^ 2 * tail b x)
  have hu := tail_cont hc
  suffices hs : 0 ≤ -r + (2 * j + D * N) * j + (-1 - D * M) * r +
      (-D * r) * M + (D * j) * N by
    unfold D j r M N at hs
    linarith only [hs]
  apply linear H.cont hu
  intro y hy
  have hp : 0 ≤ -(h y ^ 2) + (2 * h y + D * h y ^ 2 * tail b y) * j +
      (-1 - D * h y * tail b y) * r + (-D * h y ^ 2) * M + (D * h y) * N := by
    apply linear H.cont hu
    intro x hx
    unfold D
    linarith only [H.pair hc hi hg hx hy]
  linarith only [hp]

/-- Complete moment comparison for the derivative of the initial arc bound. -/
theorem Envelope.increment (H : Envelope h) (hc : ContinuousOn b (Icc 0 1))
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, h u * b u = 1) (hg : Growth b)
    (hl : 61 / 100 ≤ mean b) (hj : mean h ≤ 37 / 20)
    {x α : ℝ} (hx : 0 ≤ x) (hu : x ≤ 261 / 100) (ha : 0 ≤ α) (hs : α ≤ 1 - x / (261 / 100)) :
    mean h * (mean h - 1) / (1 + x) ≤
      2 * mean (fun y ↦ h y ^ 2 * tail b y) -
        elasticity (mean h) (mean (fun y ↦ h y ^ 2)) x α (mean b) *
          mean (fun y ↦ h y * tail b y) := by
  obtain ⟨k, hk, he, hz⟩ := parameter H.one_le hj
  have hr : Range (mean h) (mean (fun y ↦ h y ^ 2)) x α (mean b) :=
    ⟨H.one_le, hj, H.variance, hx, hu, ha, hs, hl⟩
  exact hr.increment hk he hz (H.moment_le hk he hz) (H.triangle hc hi)
    (H.covariance hc hi hg)

end ProphetSeparation.Calibration.Moment
