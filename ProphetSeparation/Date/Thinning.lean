module

public import ProphetSeparation.Date.Dominance
public import ProphetSeparation.FixedPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact selection targets by monotone thinning

Scale each type's eligibility by a scalar in the unit interval, shared
across seeds. The probability of its selection before applying its own
scalar decreases with the other multipliers. Knaster–Tarski gives the
exact target vector even when some initial probabilities vanish.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

/-- A multiplier for each conditional eligibility probability. -/
abbrev Scale (n : ℕ) := Fin n → ℝ → Set.Icc (0 : ℝ) 1

variable (I : Instance n) (a : Rule n) (x : Scale n)

def thin : Rule n where
  accept i v t := (x i v : ℝ) * a.accept i v t
  bounds i v t := ⟨mul_nonneg (x i v).property.1 (a.bounds i v t).1,
    (mul_le_of_le_one_left (a.bounds i v t).1 (x i v).property.2).trans (a.bounds i v t).2⟩
  measurable i v := measurable_const.mul (a.measurable i v)
  right i v t := continuousWithinAt_const.mul (a.right i v t)

/-- The type's payment probability before its own scalar. -/
def chance (i : Fin n) (v : ℝ) :=
  ∫ t in (0 : ℝ)..1, a.accept i v t * stock I (thin a x) (univ.erase i) t

theorem stock_anti (S : Finset (Fin n)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Antitone fun y ↦ stock I (thin a y) S t := by
  intro y z hyz
  refine prod_le_prod₀ (fun i _ ↦
    (sub_nonneg.mpr ht.2).trans (survive_mem I (thin a z) i ht.1).1) ?_
  intro i _
  refine sub_le_sub_left (mean_mono _ fun v _ ↦ ?_) 1
  refine intervalIntegral.integral_mono_on ht.1 (((thin a y).reg i v).int _ _)
    (((thin a z).reg i v).int _ _) fun u _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (show (y i v : ℝ) ≤ z i v from hyz i v) (a.bounds i v u).1

theorem chance_anti (i : Fin n) (v : ℝ) :
    Antitone fun y ↦ chance I a y i v := by
  intro y z hyz
  exact intervalIntegral.integral_mono_on zero_le_one
    (((a.reg i v).mul (regular_of_continuous (cont_stock I (thin a z) _))).int _ _)
    (((a.reg i v).mul (regular_of_continuous (cont_stock I (thin a y) _))).int _ _)
    fun t ht ↦ mul_le_mul_of_nonneg_left (stock_anti I a _ ht hyz) (a.bounds i v t).1

theorem stock_top (S : Finset (Fin n)) (t : ℝ) :
    stock I (thin a ⊤) S t = stock I a S t := by
  simp [stock, survive, thin]

theorem wait_thin : wait I a ≤ wait I (thin a x) := by
  refine intervalIntegral.integral_mono_on zero_le_one
    ((cont_stock I a univ).intervalIntegrable _ _)
    ((cont_stock I (thin a x) univ).intervalIntegrable _ _) fun t ht ↦ ?_
  have h := stock_anti I a univ ht (show x ≤ ⊤ from le_top)
  simp only [stock_top] at h
  exact h

theorem chance_ge (i : Fin n) (v : ℝ) : select I a i v ≤ chance I a x i v := by
  have h := chance_anti I a i v (show x ≤ ⊤ from le_top)
  simp only [chance, stock_top] at h
  exact h

theorem select_thin (i : Fin n) (v : ℝ) :
    select I (thin a x) i v = (x i v : ℝ) * chance I a x i v := by
  simp only [select, chance, thin, stock, mul_assoc, intervalIntegral.integral_const_mul]

theorem multipliers (q : Fin n → ℝ → ℝ) (D : Scale n → Fin n → ℝ → ℝ)
    (hD : Antitone D) (hq : ∀ i v, 0 ≤ q i v) (hle : ∀ y i v, q i v ≤ D y i v) :
    ∃ y : Scale n, ∀ i v, (y i v : ℝ) * D y i v = q i v := by
  let F : Scale n → Scale n := fun y i v ↦ ⟨q i v / D y i v, by
    obtain h | h := (hq i v).eq_or_lt
    · simp [← h]
    have hd := h.trans_le (hle y i v)
    exact ⟨(div_pos h hd).le, (div_le_one hd).mpr (hle y i v)⟩⟩
  have hm : Monotone F := by
    intro y z hyz i v
    change q i v / D y i v ≤ q i v / D z i v
    obtain h | h := (hq i v).eq_or_lt
    · simp [← h]
    exact div_le_div_of_nonneg_left h.le (h.trans_le (hle z i v)) (hD hyz i v)
  let T : Scale n →o Scale n := ⟨F, hm⟩
  refine ⟨T.lfp, fun i v ↦ ?_⟩
  have he : F T.lfp = T.lfp := T.map_lfp
  rw [← he]
  change q i v / D T.lfp i v * D (F T.lfp) i v = _
  rw [he]
  obtain h | h := (hq i v).eq_or_lt
  · simp [← h]
  exact div_mul_cancel₀ _ (h.trans_le (hle _ i v)).ne'

/-- Apply the same transformation to each draw of the seed. -/
def Mix.map {α β : Type} (m : Mix α) (f : α → β) : Mix β :=
  { m with val := fun k ↦ f (m.val k) }

theorem Mix.avg_map {α β : Type} (m : Mix α) (f : α → β) (g : β → ℝ) :
    (m.map f).avg g = m.avg (fun e ↦ g (f e)) := by
  rfl

/-- One random seed for all type targets, independent of dates and values.
The conditional selection equations also hold off support. -/
theorem credits (hn : 0 < n) (w : Selector n) {b : ℝ} (hb : 0 < b) (hc : b < c_first) :
    ∃ m : Mix (Rule n), b ≤ m.avg (wait I) ∧
      ∀ i v, m.avg (fun e ↦ select I e i v) = b * choiceProb I w i v := by
  obtain ⟨m, ht, hs⟩ := dominates I hn w hb hc
  let q (i : Fin n) (v : ℝ) := b * choiceProb I w i v
  let D (y : Scale n) (i : Fin n) (v : ℝ) := m.avg (fun e ↦ chance I e y i v)
  have hd : Antitone D := fun _ _ h i v ↦ m.avg_mono fun e ↦ chance_anti I e i v h
  have hq (i v) : 0 ≤ q i v := mul_nonneg hb.le (choiceProb_mem I w i v).1
  have hle (y i v) : q i v ≤ D y i v :=
    (hs i v).trans (m.avg_mono fun e ↦ chance_ge I e y i v)
  obtain ⟨y, hy⟩ := multipliers q D hd hq hle
  refine ⟨m.map (fun e ↦ thin e y), ?_, fun i v ↦ ?_⟩
  · rw [Mix.avg_map]
    exact ht.trans (m.avg_mono fun e ↦ wait_thin I e y)
  · rw [Mix.avg_map]
    simp only [select_thin, m.avg_mul]
    exact hy i v

end ProphetSeparation.Date
