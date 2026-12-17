module

public import ProphetSeparation.Upper.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prophet certificates by rounded survival probabilities

A single Taylor inequality bounds the probability of missing one price.
`replay_income` propagates the bound up the list, rounding survival upward
at every step. Prices and survival probabilities use the same scale.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Upper

open Real

/-- A conservative upward rounding of the product on the common scale. -/
def up (S q x : ℕ) : ℕ := q * x / S + 1

/-- Upper survival and lower income, on scales `S` and `S^2` respectively. -/
def replay (S q : ℕ) : ℕ → List ℕ → ℕ × ℕ
  | _, [] => (S, 0)
  | a, v :: vs =>
    let r := replay S q v vs
    let z := up S q r.1
    (z, r.2 + (v-a) * (S-z))

theorem upper_product {S : ℕ} (hs : 0 < S) (q x : ℕ) :
    unit S q * unit S x ≤ unit S (up S q x) := by
  have hn : q * x ≤ up S q x * S := by
    unfold up
    rw [Nat.add_mul, Nat.one_mul]
    exact (Nat.lt_div_mul_add hs).le
  unfold unit
  field_simp
  rw [Nat.mul_comm _ S] at hn
  exact_mod_cast hn

/-- One exponential upper estimate suffices for all tail ranks. -/
theorem taylor_upper {p : ℝ} (hp : 0 ≤ p) {S q : ℕ} (n : ℕ)
    (hc : 1 ≤ unit S q * ∑ i ∈ Finset.range n, p ^ i / (i.factorial : ℝ)) :
    exp (-p) ≤ unit S q := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact hc.trans (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hp n)
    (by unfold unit; positivity))

private theorem timed_gap {S a b z : ℕ} {x : ℝ} (hs : 0 < S)
    (hab : unit S a ≤ unit S b) (hx : x ≤ 1) (hz : x ≤ unit S z) :
    (((b-a)*(S-z) : ℕ) : ℝ) / S^2 ≤ (unit S b - unit S a) * (1-x) := by
  have hu : (a : ℝ) ≤ b := (div_le_div_iff_of_pos_right
    (show (0 : ℝ) < S by positivity)).mp hab
  rcases le_total S z with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero, Nat.cast_zero, zero_div]
    exact mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hx)
  · refine le_trans (b := (unit S b - unit S a) * (1 - unit S z)) ?_
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hz _) (sub_nonneg.mpr hab))
    rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_sub (Nat.cast_le.mp hu)]
    unfold unit
    field_simp
    exact le_rfl

theorem replay_income {S q : ℕ} {p u : ℝ} (hs : 0 < S) (hp : 0 ≤ p)
    (hq : exp (-p) ≤ unit S q) {a : ℕ} {vs : List ℕ}
    (ho : Ordered u (unit S a) (vs.map (unit S))) :
    exp (-(vs.length * p)) ≤ unit S (replay S q a vs).1 ∧
    ((replay S q a vs).2 : ℝ) / S^2 ≤ income p (unit S a) (vs.map (unit S)) := by
  induction vs generalizing a with
  | nil => simp [unit, replay, income, hs.ne']
  | cons v vs ih =>
    obtain ⟨hl, ho⟩ := ho
    obtain ⟨he, hi⟩ := ih ho
    have e : exp (-((vs.length + 1 : ℕ) * p)) ≤ unit S (up S q (replay S q v vs).1) := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add, add_comm, exp_add]
      exact (mul_le_mul hq he (exp_pos _).le (by unfold unit; positivity)).trans
        (upper_product hs _ _)
    refine ⟨e, ?_⟩
    simp only [replay, List.map_cons, income, List.length_map]
    rw [Nat.cast_add, add_div, add_comm]
    exact add_le_add (timed_gap hs hl (exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hp))) e) hi

/-- Income decoded from a grid, independent of the competitor count. -/
theorem Grid.income_le {G : Grid} (hg : G.good = true) {q m : ℕ}
    (hq : exp (-unit G.den G.num) ≤ unit G.S q)
    (h : m ≤ (replay G.S q G.base G.tree.prices).2) :
    (m : ℝ) / G.S^2 ≤ income (G.profile hg).p (G.profile hg).a (G.profile hg).vs := by
  have hr := replay_income (Grid.good_iff.mp hg).1.1 (G.profile hg).rate hq
    (a := G.base) (vs := G.tree.prices) (G.profile hg).ordered
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)).trans hr.2

end ProphetSeparation.Upper
