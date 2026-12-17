module

public import ProphetSeparation.Online.Phase.Compose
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


namespace Market
variable {n p : ℕ} {η A : ℝ} (m : Market n)

include m

theorem population : 0 < n := by
  by_contra! h
  have hu : (univ : Finset (Fin n)) = ∅ := card_eq_zero.mp (by simpa using h)
  have hv := m.V_full
  rw [hu,V,bestOf,card_empty,bellman,zero_div] at hv
  exact zero_ne_one hv

/-- Descend in price until the strict tail grows by the specified
factor, or the next test would use a nonpositive price. -/
theorem scan (a : Accuracy η) :
    ∃ x A : ℝ, x ∈ Set.Icc (0:ℝ) 2 ∧ 1 ≤ A ∧
      A ≤ η^8 * 2^phaseLimit η ∧ m.tailSum x ≤ A ∧
      (x ≤ η ∨ A ≤ η^10 * m.tailSum (x-η)) := by
  classical
  let J := ⌈2/η⌉₊
  let q (j : ℕ) := 2 - j*η
  let u (j : ℕ) := (1/η)^(10*j)
  let test (j : ℕ) := q j ≤ η ∨ u j ≤ η^10*m.tailSum (q j - η)
  have hp := a.pos
  have hJ : test J := by
    left
    have h := (div_le_iff₀ hp).mp (Nat.le_ceil (2/η))
    unfold J q
    linarith
  have h : ∃ j, test j := ⟨J,hJ⟩
  let j := Nat.find h
  have hu : j ≤ J := Nat.find_min' h hJ
  have hh : 0 ≤ q j ∧ m.tailSum (q j) ≤ u j := by
    suffices ∀ i, i ≤ j → 0 ≤ q i ∧ m.tailSum (q i) ≤ u i from this j le_rfl
    rintro (_|i) hi
    · simpa [q,u] using m.tail_two
    · have hm := Nat.find_min h (show i < j from hi)
      unfold test at hm
      push Not at hm
      rw [show q (i+1) = q i - η by unfold q;push_cast;ring]
      refine ⟨sub_nonneg.mpr hm.1.le,?_⟩
      have he : u i = η^10 * u (i+1) := by
        unfold u
        rw [Nat.mul_succ,pow_add]
        field_simp
      exact le_of_mul_le_mul_left (hm.2.le.trans_eq he) (by positivity)
  refine ⟨q j,u j,⟨hh.1,sub_le_self _ (by positivity)⟩,
    one_le_pow₀ (show 1 ≤ 1/η by linarith [a.inv]),?_,hh.2,Nat.find_spec h⟩
  have hb : 1/η ≤ (2:ℝ)^Nat.clog 2 ⌈1/η⌉₊ :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _)
  have hl : (1/η)^(8+10*j) ≤ (2:ℝ)^phaseLimit η := by
    refine (pow_le_pow_left₀ (by positivity) hb _).trans ?_
    rw [← pow_mul,mul_comm]
    apply pow_le_pow_right₀ (by norm_num)
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left 10 hu) 8)).trans
      (Nat.le_add_left ..)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [pow_add]
  unfold u
  field_simp

/-- Stop halving on first reaching a singleton or a sufficiently
thin sample. In the latter case we also control the overshoot. -/
theorem schedule (a : Accuracy η) (ha : 1 ≤ A) (hu : A ≤ η^8 * 2^phaseLimit η) :
    ∃ p, Schedule η n p ∧ (left n p ≤ 1 ∨
      ((left n p:ℝ)/n * A ≤ η^8 ∧ η^8 ≤ 3*((left n p:ℝ)/n)*A)) := by
  classical
  have hn := m.population
  have hn' : 0 < (n:ℝ) := by positivity
  let cut (r : ℕ) := left n r ≤ 1 ∨ (left n r:ℝ)/n * A ≤ η^8
  have active (r : ℕ) (h : ¬cut r) :
      2 ≤ left n r ∧ n < left n r * 2^phaseLimit η := by
    unfold cut at h
    push Not at h
    have hp := a.pos
    refine ⟨h.1,?_⟩
    have hh := h.2.trans_le (mul_le_mul_of_nonneg_left hu (by positivity))
    rw [div_mul_eq_mul_div,lt_div_iff₀ hn'] at hh
    have hw : (n:ℝ) < left n r * (2:ℝ)^phaseLimit η := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ η^8 by positivity)
      linarith only [hh]
    exact_mod_cast hw
  have h0 : cut (phaseLimit η) := by
    by_contra h
    exact (active _ h).2.not_ge (Nat.div_mul_le_self _ _)
  have h : ∃ r, cut r := ⟨_,h0⟩
  let p := Nat.find h
  have hs (r) (hr : r < p) := active r (Nat.find_min h hr)
  have s : Schedule η n p :=
    ⟨a,Nat.find_min' h h0,fun r hr ↦ (hs r hr).1,fun r hr ↦ (hs r hr).2.le⟩
  refine ⟨p,s,?_⟩
  rcases Nat.find_spec h with h1|h1
  · exact Or.inl h1
  right
  refine ⟨h1,?_⟩
  by_cases hp : p = 0
  · rw [hp,left_zero,div_self hn'.ne']
    linarith only [pow_le_one₀ a.pos.le a.unit (n := 8),ha]
  have he : p-1 < p := by omega
  have hh : η^8 < (left n (p-1):ℝ)/n * A :=
    not_le.mp (fun hh ↦ Nat.find_min h he (Or.inr hh))
  have hl := s.short he
  rw [Nat.sub_add_cancel (by omega)] at hl
  refine hh.le.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans ha))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hl) hn'.le

end Market

end Phase

end ProphetSeparation.Online
