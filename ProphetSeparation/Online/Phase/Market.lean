module

public import ProphetSeparation.Online.Phase.Reset
public import ProphetSeparation.Window.High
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

/-- Normalize by this instance's online value. The zero case requires no
memory and is treated separately. -/
structure Market (n : ℕ) where
  I : Instance n
  pos : 0 < online I

namespace Market

variable {n : ℕ} (m : Market n)

abbrev o : ℝ := online m.I
def G (i : Fin n) (x : ℝ) := gain (m.I i) (x*m.o) / m.o
def step (i : Fin n) (x : ℝ) := x + m.G i x
def V (S : Finset (Fin n)) := bestOf m.I S / m.o
def prob (z : ℝ) (i : Fin n) := qual (m.I i) (z*m.o)
def miss (z : ℝ) (S : Finset (Fin n)) := ∏ i ∈ S, (1-m.prob z i)
def tailSum (x : ℝ) := Scan.count m.I (x*m.o)
def total (x : ℝ) := ∑ i, m.G i x
def drop (S : Finset (Fin n)) (i : Fin n) := m.V S - m.V (S.erase i)
def update (Y : Finset (Fin n) → ℝ) (S : Finset (Fin n)) (i : Fin n) :=
  m.step i (Y (S.erase i))
def bell (Y : Finset (Fin n) → ℝ) := down (m.update Y)

theorem prob_mem (z : ℝ) (i) : m.prob z i ∈ Set.Icc (0:ℝ) 1 := qual_mem _ _
theorem miss_mem (z : ℝ) (S) : m.miss z S ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun i _ ↦ sub_nonneg.mpr (m.prob_mem z i).2,
    prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (m.prob_mem z i).2)
      fun i _ ↦ sub_le_self _ (m.prob_mem z i).1⟩

theorem anti (i) : Antitone (m.G i) := fun _ _ h ↦
  div_le_div_of_nonneg_right (ganti _ (mul_le_mul_of_nonneg_right h m.pos.le)) m.pos.le
theorem G_mem (i) {x} (hx : 0 ≤ x) : m.G i x ∈ Set.Icc (0:ℝ) 1 := by
  have h := gain_mem (m.I i) (mul_nonneg hx m.pos.le)
  exact ⟨div_nonneg h.1 m.pos.le,(div_le_one m.pos).mpr (h.2.trans (Window.mean_le m.I i))⟩
theorem step_eq (i x) : m.step i x = T (m.I i) (x*m.o) / m.o := by
  have hp : 0 < m.o := m.pos
  rw [step,G,T_eq,add_div,mul_div_cancel_right₀ _ hp.ne']
theorem mono (i) : Monotone (m.step i) := by
  intro x y h
  rw [step_eq,step_eq]
  exact div_le_div_of_nonneg_right (T_mono _ (mul_le_mul_of_nonneg_right h m.pos.le)) m.pos.le

theorem step_diff (i x y) :
    (m.step i x-m.step i y)^2 ≤ (m.step i x-m.step i y)*(x-y) := by
  rw [sq]
  rcases le_total y x with h|h
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (m.mono i h))
    unfold step
    linarith [m.anti i h]
  · apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr (m.mono i h))
    unfold step
    linarith [m.anti i h]

theorem val_mem (S) : m.V S ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (bellman_nonneg m.I _ _) m.pos.le,(div_le_one m.pos).mpr (Window.value_le m.I S)⟩

@[simp] theorem V_full : m.V univ = 1 := by
  unfold V bestOf
  rw [card_univ,Fintype.card_fin]
  exact div_self m.pos.ne'

theorem V_le {S T} (h : S ⊆ T) : m.V S ≤ m.V T :=
  div_le_div_of_nonneg_right (Window.value_mono m.I h) m.pos.le

theorem drop_nn (S i) : 0 ≤ m.drop S i := sub_nonneg.mpr (m.V_le (erase_subset _ _))
theorem drops (S) : ∑ i ∈ S, m.drop S i ≤ m.V S := by
  simp only [drop,V,← sub_div,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Window.drops m.I S) m.pos.le

theorem total_one : m.total 1 ≤ 1 := by
  simp only [total,G,one_mul,← sum_div]
  exact (div_le_one m.pos).mpr (total_gain _)

theorem bell_eq (S) : m.bell m.V S = m.V S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp [bell,down,V,bestOf,bellman]
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr hs.card_pos
  apply mul_left_cancel₀ hp.ne'
  rw [bell,down,card_mul_expect,V,← mul_div_assoc,best_sum,sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [update,step_eq,V,div_mul_cancel₀ _ m.pos.ne']

theorem weak (z : ℝ) (S) : z*(1-m.miss z S) ≤ m.V S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simpa [miss] using (m.val_mem ∅).1
    rw [← m.bell_eq S, bell,down,← expect_const hs (z*(1-m.miss z S))]
    refine expect_le_expect fun i hi ↦ ?_
    rw [update,step_eq,le_div_iff₀ m.pos,mul_right_comm,miss,← mul_prod_erase _ _ hi]
    change z*m.o * (1-(1-qual (m.I i) (z*m.o))*m.miss z (S.erase i)) ≤ _
    rw [weak_pay,T]
    refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ ((m.I i).mass_nonneg v hv)
    dsimp
    split
    next h => exact h.trans (le_max_left _ _)
    next =>
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (ih _ (erase_ssubset hi)) m.pos.le).trans (le_max_right _ _)

theorem excess {q : ℝ} (hq : 0 ≤ q) (S) : m.V S ≤ q+∑ i ∈ S, m.G i q := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simpa [V,bestOf,bellman] using hq
    rw [← m.bell_eq S,bell,down,← expect_const hs (q+∑ i ∈ S, m.G i q)]
    refine expect_le_expect fun i hi ↦ (m.mono i (ih _ (erase_ssubset hi))).trans ?_
    rw [step,← add_sum_erase S (fun j ↦ m.G j q) hi]
    have he := m.anti i (le_add_of_nonneg_right (sum_nonneg
      (s := S.erase i) fun j _ ↦ (m.G_mem j hq).1) (a := q))
    linarith

end Market

end Phase

end ProphetSeparation.Online
