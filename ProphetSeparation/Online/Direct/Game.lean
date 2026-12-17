module

public import ProphetSeparation.Online.Direct.Decision
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Auxiliary stopping game with a cash option

The game ends with a cash payment when b labels remain. Before then the
decision maker may take an increasing size-dependent floor. Its value is
monotone under adding a label and has controlled sensitivity to swaps.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Direct

open Finset Phase
open scoped BigOperators

/-- Data of a game with a cash option. -/
structure Game (n : ℕ) where
  m : Phase.Market n
  b : ℕ
  z : ℕ → ℝ
  mono : Monotone z
  nn : ∀ s, 0 ≤ z s

namespace Game
variable {n : ℕ} (G : Game n)

/-- Backward recursion with the size supplied separately. -/
def play : ℕ → Finset (Fin n) → ℝ
  | 0, _ => G.z 0
  | t+1, S => if t+1 ≤ G.b then G.z (t+1) else
      max (G.z (t+1)) (G.m.bell (play t) S)

/-- Value when cash is available. -/
def V (S : Finset (Fin n)) := G.play S.card S

variable {S : Finset (Fin n)}

theorem terminal (hs : S.card ≤ G.b) : G.V S = G.z S.card := by
  unfold V
  cases he : S.card with
  | zero => rfl
  | succ t =>
    rw [play, ite_eq_left (he ▸ hs)]

theorem live (hs : G.b < S.card) :
    G.V S = max (G.z S.card) (G.m.bell G.V S) := by
  unfold V
  obtain ⟨t, he⟩ := Nat.exists_eq_succ_of_ne_zero (show S.card ≠ 0 by omega)
  rw [he, play, ite_eq_right (by omega)]
  congr 1
  exact expect_congr rfl fun i hi ↦ by
    rw [Phase.Market.update, Phase.Market.update, card_erase_of_mem hi, he, Nat.succ_sub_one]

theorem floor (S) : G.z S.card ≤ G.V S := by
  rcases le_or_gt S.card G.b with h|h
  · exact (G.terminal h).ge
  · rw [G.live h]
    exact le_max_left ..

theorem nonneg (S) : 0 ≤ G.V S := (G.nn _).trans (G.floor _)

theorem dominates (hs : G.b < S.card) : G.m.bell G.V S ≤ G.V S := by
  rw [G.live hs]
  exact le_max_right ..

theorem waiting (hs : G.b < S.card) (hz : G.z S.card ≤ G.z (S.card-1)) :
    G.V S = G.m.bell G.V S := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  rw [G.live hs]
  apply max_eq_right
  refine hz.trans ?_
  conv_lhs => rw [← expect_const hn (G.z (S.card-1))]
  refine expect_le_expect fun i hi ↦ ?_
  rw [← card_erase_of_mem hi]
  exact (G.floor _).trans (le_add_of_nonneg_right (G.m.G_mem _ (G.nonneg _)).1)

private theorem common (i) (hi : i ∉ S) :
    (S.card + 1 : ℝ) * G.m.bell G.V (insert i S) =
      G.m.step i (G.V S) + ∑ j ∈ S, G.m.step j (G.V (insert i (S.erase j))) := by
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, ← card_insert_of_notMem hi, Phase.Market.bell, down,
    card_mul_expect, sum_insert hi, Phase.Market.update, erase_insert hi]
  congr 1
  exact sum_congr rfl fun j hj ↦ by
    rw [Phase.Market.update, erase_insert_of_ne (show i ≠ j by rintro rfl; contradiction)]

/-- Ignoring an extra label is feasible since exercise prices increase with size. -/
theorem monotone : Monotone G.V := by
  apply monotone_iff_forall_le_insert.mpr
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro i hi
    have hz := (G.mono (card_le_card (subset_insert i S))).trans (G.floor _)
    rcases le_or_gt S.card G.b with h|h
    · exact (G.terminal h).le.trans hz
    rw [G.live h]
    refine max_le hz (le_trans ?_ (G.dominates (S := insert i S) (by
      rw [card_insert_of_notMem hi]; omega)))
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < S.card + 1)
    rw [G.common i hi, add_mul, one_mul, add_comm, Phase.Market.bell, down, card_mul_expect]
    refine add_le_add ((G.dominates h).trans
      (le_add_of_nonneg_right (G.m.G_mem i (G.nonneg S)).1)) ?_
    exact sum_le_sum fun j hj ↦ G.m.mono j (ih _ (erase_ssubset hj)
      (fun hh ↦ hi (mem_of_mem_erase hh)))

/-- Cumulative gains up to, but excluding, the given size. -/
def weight (i : Fin n) (t : ℕ) := ∑ r ∈ range t, G.m.G i (G.z r)

theorem weight_nn (i t) : 0 ≤ G.weight i t :=
  sum_nonneg fun _ _ ↦ (G.m.G_mem _ (G.nn _)).1

private theorem scaled {x y c d : ℝ} (i : Fin n) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : c * (x - y) ≤ d) : c * (G.m.step i x - G.m.step i y) ≤ d := by
  rcases le_total x y with he|he
  · exact (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (G.m.mono i he))).trans hd
  · exact (mul_le_mul_of_nonneg_left
      (show G.m.step i x - G.m.step i y ≤ x - y by
        unfold Phase.Market.step
        linarith [G.m.anti i he]) hc).trans h

private theorem swap_insert (i j : Fin n) (hi : i ∉ S) (hj : j ∉ S) :
    (S.card + 1 : ℝ) * (G.V (insert i S) - G.V (insert j S)) ≤
      G.weight i (S.card+1) + G.weight j (S.card+1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hpos : 0 < (S.card + 1 : ℝ) := by positivity
    have hz := add_nonneg (G.weight_nn i (S.card+1)) (G.weight_nn j (S.card+1))
    by_cases h : G.V (insert i S) ≤ G.V (insert j S)
    · exact (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr h)).trans hz
    have hf : G.z (insert i S).card ≤ G.V (insert j S) := by
      rw [card_insert_of_notMem hi, ← card_insert_of_notMem hj]
      exact G.floor _
    have ht : G.b < S.card + 1 := by
      by_contra! he
      exact h ((G.terminal (by rwa [card_insert_of_notMem hi])).le.trans hf)
    have eq : G.V (insert i S) = G.m.bell G.V (insert i S) := by
      have he := G.live (S := insert i S) (by rwa [card_insert_of_notMem hi])
      exact (max_choice _ _).elim (fun hh ↦ (h (he.le.trans (hh.le.trans hf))).elim)
        (fun hh ↦ he.trans hh)
    have hstep :
        (∑ l ∈ S, (G.m.step l (G.V (insert i (S.erase l))) -
          G.m.step l (G.V (insert j (S.erase l))))) ≤ G.weight i S.card + G.weight j S.card := by
      rcases S.eq_empty_or_nonempty with he|he
      · rw [he, sum_empty]
        exact add_nonneg (G.weight_nn ..) (G.weight_nn ..)
      have hc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr he.card_pos
      apply le_of_mul_le_mul_left _ hc
      rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun l hl ↦ G.scaled l hc.le
        (add_nonneg (G.weight_nn ..) (G.weight_nn ..)) ?_
      have hi' : i ∉ S.erase l := fun h ↦ hi (mem_of_mem_erase h)
      have hj' : j ∉ S.erase l := fun h ↦ hj (mem_of_mem_erase h)
      have hx := ih _ (erase_ssubset hl) hi' hj'
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, card_erase_add_one hl] at hx
      exact hx
    rw [eq, mul_sub]
    refine (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (G.dominates (S := insert j S) (by rwa [card_insert_of_notMem hj])) hpos.le) _).trans ?_
    rw [G.common i hi, G.common j hj, Phase.Market.step, Phase.Market.step,
      show G.weight i (S.card+1) = G.weight i S.card + G.m.G i (G.z S.card) from
        sum_range_succ _ _, show G.weight j (S.card+1) =
          G.weight j S.card + G.m.G j (G.z S.card) from sum_range_succ _ _]
    rw [sum_sub_distrib] at hstep
    linarith only [hstep, G.m.anti i (G.floor S), (G.m.G_mem j (G.nonneg S)).1,
      (G.m.G_mem j (G.nn S.card)).1]

private theorem extend_weight (i) {τ : ℝ} {e t : ℕ} (he : 0 < e)
    (h : G.weight i e ≤ e * τ) (het : e ≤ t) : G.weight i t ≤ t * τ := by
  have hs : G.m.G i (G.z e) ≤ τ := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr he : 0 < (e : ℝ))
    refine le_trans ?_ h
    simpa only [weight, sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range e) (f := fun _ ↦ G.m.G i (G.z e))
        fun j hj ↦ G.m.anti i (G.mono (mem_range.mp hj).le))
  induction t, het using Nat.le_induction with
  | base => exact h
  | succ t ht ih =>
    rw [weight, sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih ((G.m.anti i (G.mono ht)).trans hs)

/-- The designated labels of a phase ending at size e. -/
def designated (e : ℕ) (τ : ℝ) :=
  if e = 0 then univ else univ.filter fun i ↦ e * τ < G.weight i e

/-- Every exchange of undesignated labels changes the value by at most 2τ. -/
theorem swaps (P : Finset (Fin n)) {e s : ℕ} (he : e ≤ s) (τ : ℝ) :
    Swaps P (G.designated e τ) G.V s (2 * τ) := by
  intro R hr i hi hid j hj hjr
  have hp : 0 < e := by by_contra! h; simp [designated, Nat.eq_zero_of_le_zero h] at hid
  have hjd := (mem_sdiff.mp hj).2
  simp only [designated, ite_eq_right hp.ne', mem_filter, mem_univ, true_and,
    not_lt] at hid hjd
  have hc := (mem_powersetCard.mp hr).2
  have h := G.swap_insert (S := R.erase i) i j (notMem_erase _ _)
    (fun hh ↦ hjr (mem_of_mem_erase hh))
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, card_erase_add_one hi, insert_erase hi, hc] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (hp.trans_le he) : 0 < (s : ℝ))
  linarith only [h, G.extend_weight i hp hid he, G.extend_weight j hp hjd he]

end Game
end ProphetSeparation.Online.Direct
