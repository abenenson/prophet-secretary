module

public import ProphetSeparation.Online.Phase.Sampling
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset PolyMemory
open scoped BigOperators

namespace Phase


open Flags
namespace Market
variable {n : ℕ} (m : Market n) {A x y : ℝ}

theorem tail_anti : Antitone m.tailSum := by
  intro x y h
  unfold tailSum Scan.count
  exact sum_le_sum fun i _ ↦ Flags.tail_anti (m.I i) (mul_le_mul_of_nonneg_right h m.pos.le)

theorem total_anti : Antitone m.total :=
  fun _ _ h ↦ sum_le_sum fun i _ ↦ m.anti i h

theorem total_nn (hx : 0 ≤ x) : 0 ≤ m.total x :=
  sum_nonneg fun i _ ↦ (m.G_mem i hx).1

theorem total_diff (h : x ≤ y) : m.total x - m.total y ≤ (y-x)*m.tailSum x := by
  unfold total tailSum Scan.count
  rw [← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [G,G,← sub_div,div_le_iff₀ m.pos,mul_right_comm]
  unfold gain tail Law.mean
  rw [← sum_sub_distrib,mul_sum]
  have hm := mul_le_mul_of_nonneg_right h m.pos.le
  refine sum_le_sum fun v hv ↦ ?_
  rw [← mul_sub,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((m.I i).mass_nonneg v hv)
  dsimp
  simp only [max_def]
  split_ifs <;> linarith

theorem total_le (hx : 0 ≤ x) : m.total x ≤ 1 + m.tailSum x := by
  have hh : 0 ≤ m.tailSum x := by
    unfold tailSum Scan.count
    exact sum_nonneg fun i _ ↦ (tail_mem (m.I i) _).1
  rcases le_total x 1 with h|h
  · linarith only [m.total_diff h,m.total_one,mul_nonneg hx hh]
  · exact ((m.total_anti h).trans m.total_one).trans (le_add_of_nonneg_right hh)

theorem tail_two : m.tailSum 2 ≤ 1 := by
  unfold tailSum Scan.count
  refine le_trans (sum_le_sum fun i _ ↦ ?_) m.total_one
  rw [G,le_div_iff₀ m.pos,one_mul]
  unfold tail gain Law.mean
  rw [sum_mul]
  refine sum_le_sum fun v hv ↦ ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((m.I i).mass_nonneg v hv)
  dsimp
  split <;> linarith [le_max_left v m.o,le_max_right v m.o]

/-- The least nonnegative normalized price with strict tail at most
the quota. Quotas below one use the price at one. -/
def price (A : ℝ) : ℝ :=
  (Scan.quantile m.I (le_max_left 1 A) m.pos).choose / m.o

private theorem chosen (A : ℝ) :
    0 ≤ m.price A ∧ m.tailSum (m.price A) ≤ max 1 A ∧
      ∀ x, 0 ≤ x → m.tailSum x ≤ max 1 A → m.price A ≤ x := by
  have h := (Scan.quantile m.I (le_max_left 1 A) m.pos).choose_spec
  unfold price tailSum
  rw [div_mul_cancel₀ _ m.pos.ne']
  exact ⟨div_nonneg h.1 m.pos.le,h.2.1,fun x hx he ↦
    (div_le_iff₀ m.pos).mpr (h.2.2 _ (mul_nonneg hx m.pos.le) he)⟩

theorem price_mem (A : ℝ) : m.price A ∈ Set.Icc (0:ℝ) 2 :=
  ⟨(m.chosen A).1,(m.chosen A).2.2 _ (by norm_num) (m.tail_two.trans (le_max_left _ _))⟩

theorem price_anti : Antitone m.price := fun a b h ↦
  (m.chosen b).2.2 _ (m.chosen a).1 ((m.chosen a).2.1.trans (max_le_max_left _ h))

theorem price_tail (ha : 1 ≤ A) : m.tailSum (m.price A) ≤ A := by
  simpa [max_eq_right ha] using (m.chosen A).2.1

theorem price_weak (ha : 1 ≤ A) (hp : 0 < m.price A) :
    A < ∑ i, m.prob (m.price A) i := by
  let X := insert (0:ℝ) (univ.biUnion fun i ↦ (m.I i).support)
  let Y := X.filter (· < m.price A*m.o)
  have h0 : 0 ∈ Y := mem_filter.mpr ⟨mem_insert_self ..,mul_pos hp m.pos⟩
  let z := Y.max' ⟨0,h0⟩
  have hz : z < m.price A*m.o := (mem_filter.mp (Y.max'_mem ⟨0,h0⟩)).2
  have hl : 0 ≤ z := Y.le_max' _ h0
  have hu : A < Scan.count m.I z := by
    by_contra! h
    have ht := (m.chosen A).2.2 (z/m.o) (div_nonneg hl m.pos.le)
    rw [tailSum,div_mul_cancel₀ _ m.pos.ne', max_eq_right ha] at ht
    exact hz.not_ge ((le_div_iff₀ m.pos).mp (ht h))
  refine lt_of_lt_of_le hu (sum_le_sum fun i _ ↦ sum_le_sum fun v hv ↦ ?_)
  apply mul_le_mul_of_nonneg_left _ ((m.I i).mass_nonneg v hv)
  dsimp
  have he (h : v < m.price A*m.o) : v ≤ z :=
    Y.le_max' _ (mem_filter.mpr ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩),h⟩)
  split_ifs <;> grind

end Market

end Phase

end ProphetSeparation.Online
