module

public import ProphetSeparation.Date.Separation
public import ProphetSeparation.Date.Bonus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint guarantees on the individual types and on expected stopping time

Use unconditional coordinates (including on types of mass zero) for
separation. Recover conditional inequalities using the convention of
zero winning probability for a type of mass zero.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n)

/-- A coordinate for each type, and one more coordinate for expected time. -/
abbrev Axis := Option (Σ i, ↥(I i).support)

/-- Unconditional type probabilities in the finite credit vector. -/
def vector (T : ℝ) (x : Fin n → ℝ → ℝ) : Axis I → ℝ
  | none => T
  | some ⟨i, v⟩ => (I i).mass v * x i v

def typePrices (p : Axis I → ℝ) (hp : ∀ j, 0 ≤ p j) : Prices I :=
  ⟨fun i v ↦ if h : v ∈ (I i).support then p (some ⟨i, ⟨v,h⟩⟩) else 0, by
    intro i v h
    rw [dite_eq_left h]
    apply hp
  ⟩

theorem price_vector (p : Axis I → ℝ) (hp : ∀ j, 0 ≤ p j) (T : ℝ) (x : Fin n → ℝ → ℝ) :
    ∑ j, p j * vector I T x j = p none * T + score I (typePrices I p hp).val x := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  change p none * T + _ = _
  refine congrArg (_ + ·) (sum_congr rfl fun i _ ↦ ?_)
  rw [Law.mean, ← (I i).support.sum_attach]
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [typePrices, vector, dite_eq_left v.property]
  ring

theorem dominates (hn : 0 < n) (w : Selector n) {b : ℝ} (hb : 0 < b) (hc : b < c_first) :
    ∃ m : Mix (Rule n), b ≤ m.avg (wait I) ∧
      ∀ i v, b * choiceProb I w i v ≤ m.avg (fun a ↦ select I a i v) := by
  obtain ⟨d, hd, hd'⟩ := exists_between hc
  let X (a : Rule n) := vector I (wait I a) (select I a)
  let t := vector I 1 (choiceProb I w)
  have hx : ∀ a j, 0 ≤ X a j := by
    rintro a (_ | ⟨i, v⟩)
    · exact wait_nn I a
    · exact mul_nonneg ((I i).mass_nonneg _ v.property) (select_nn I a i v)
  have hs (p : Axis I → ℝ) (hp : ∀ j, 0 ≤ p j) :
      ∃ a, d * (∑ j, p j * t j) ≤ ∑ j, p j * X a j := by
    obtain ⟨a, ha⟩ := support I hn w (typePrices I p hp) (hp none) (hb.trans hd) hd'
    refine ⟨a, ?_⟩
    unfold t X
    rw [price_vector I p hp, price_vector I p hp, mul_one]
    exact ha
  obtain ⟨m, hm⟩ := simultaneous X t hd hb.le hx hs
  refine ⟨m, ?_, fun i v ↦ ?_⟩
  · simpa only [X, t, vector, mul_one] using hm none
  by_cases h : v ∈ (I i).support ∧ 0 < (I i).mass v
  · have he := hm (some ⟨i, ⟨v,h.1⟩⟩)
    simp only [X, t, vector, m.avg_mul, mul_left_comm b] at he
    exact le_of_mul_le_mul_left he h.2
  have hz : choiceProb I w i v = 0 := by
    rw [choiceProb]
    split
    · rename_i hv
      have hm0 := le_antisymm (le_of_not_gt fun ht ↦ h ⟨hv,ht⟩) ((I i).mass_nonneg v hv)
      rw [hm0, div_zero]
    · rfl
  rw [hz, mul_zero]
  exact m.avg_nn fun a ↦ select_nn I a i v

end ProphetSeparation.Date
