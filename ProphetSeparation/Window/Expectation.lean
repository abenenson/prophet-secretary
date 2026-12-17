module

public import ProphetSeparation.Date.Thinning
public import ProphetSeparation.Window.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expectations over seeds and over types

The common seed is sampled once, before the independent values and dates.
Both probability spaces used in the credit argument are finite.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable {α β : Type} (m : Mix α) (L : Law)

theorem mean_add (f g : ℝ → ℝ) :
    L.mean (fun v ↦ f v + g v) = L.mean f + L.mean g := by
  simp only [Law.mean, mul_add, sum_add_distrib]

theorem mean_sub (f g : ℝ → ℝ) :
    L.mean (fun v ↦ f v - g v) = L.mean f - L.mean g := by
  simp only [Law.mean, mul_sub, sum_sub_distrib]

theorem mean_mul (c : ℝ) (f : ℝ → ℝ) :
    L.mean (fun v ↦ c * f v) = c * L.mean f := by
  simp only [Law.mean, mul_left_comm c, mul_sum]

theorem mean_mul_right (c : ℝ) (f : ℝ → ℝ) :
    L.mean (fun v ↦ f v * c) = L.mean f * c := by
  simp only [Law.mean, sum_mul, mul_assoc]

theorem avg_add (f g : α → ℝ) :
    m.avg (fun a ↦ f a + g a) = m.avg f + m.avg g := by
  simp only [Mix.avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : α → ℝ) :
    m.avg (fun a ↦ f a - g a) = m.avg f - m.avg g := by
  simp only [Mix.avg, mul_sub, sum_sub_distrib]

theorem avg_sum (S : Finset β) (f : α → β → ℝ) :
    m.avg (fun a ↦ ∑ i ∈ S, f a i) = ∑ i ∈ S, m.avg (fun a ↦ f a i) := by
  simp only [Mix.avg, mul_sum]
  rw [sum_comm]

theorem avg_mean (f : α → ℝ → ℝ) :
    m.avg (fun a ↦ L.mean (f a)) = L.mean (fun v ↦ m.avg (fun a ↦ f a v)) := by
  simp only [Law.mean, Mix.avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem avg_exists {f : α → ℝ} {b : ℝ} (h : b < m.avg f) : ∃ a, b < f a := by
  by_contra! he
  exact h.not_ge ((m.avg_mono (g := fun _ ↦ b) he).trans_eq (m.avg_const b))

theorem mean_congr {f g : ℝ → ℝ} (h : ∀ v ∈ L.support, f v = g v) :
    L.mean f = L.mean g := by
  exact sum_congr rfl fun v hv ↦ by rw [h v hv]

/-- Total mass-weighted contribution across all types. -/
def amount (I : Instance n) (f : Fin n → ℝ → ℝ) := ∑ i, (I i).mean (f i)

variable (I : Instance n)

theorem amount_mono {f g : Fin n → ℝ → ℝ} (h : ∀ i v, v ∈ (I i).support → f i v ≤ g i v) :
    amount I f ≤ amount I g := by
  exact sum_le_sum fun i _ ↦ mean_mono _ (h i)

theorem amount_nn {f : Fin n → ℝ → ℝ} (h : ∀ i v, v ∈ (I i).support → 0 ≤ f i v) :
    0 ≤ amount I f := by
  exact sum_nonneg fun i _ ↦ mean_nn _ (h i)

theorem amount_congr {f g : Fin n → ℝ → ℝ} (h : ∀ i v, v ∈ (I i).support → f i v = g i v) :
    amount I f = amount I g := by
  exact sum_congr rfl fun i _ ↦ mean_congr _ (h i)

theorem amount_add (f g : Fin n → ℝ → ℝ) :
    amount I (fun i v ↦ f i v + g i v) = amount I f + amount I g := by
  simp only [amount, mean_add, sum_add_distrib]

theorem amount_sub (f g : Fin n → ℝ → ℝ) :
    amount I (fun i v ↦ f i v - g i v) = amount I f - amount I g := by
  simp only [amount, mean_sub, sum_sub_distrib]

theorem amount_mul (c : ℝ) (f : Fin n → ℝ → ℝ) :
    amount I (fun i v ↦ c * f i v) = c * amount I f := by
  simp only [amount, mean_mul, mul_sum]

theorem avg_amount (f : α → Fin n → ℝ → ℝ) :
    m.avg (fun a ↦ amount I (f a)) = amount I (fun i v ↦ m.avg (fun a ↦ f a i v)) := by
  unfold amount
  rw [avg_sum]
  exact sum_congr rfl fun _ _ ↦ avg_mean _ _ _

theorem integral_amount (f : ℝ → Fin n → ℝ → ℝ)
    (hf : ∀ i v, v ∈ (I i).support → Regular (fun t ↦ f t i v)) (s t : ℝ) :
    (∫ u in s..t, amount I (f u)) = amount I (fun i v ↦ ∫ u in s..t, f u i v) := by
  unfold amount
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦
    (reg_mean (I i) (F := fun v u ↦ f u i v) (hf i)).int _ _)]
  exact sum_congr rfl fun i _ ↦ mean_integral _ _ (hf i) s t

end ProphetSeparation.Window
