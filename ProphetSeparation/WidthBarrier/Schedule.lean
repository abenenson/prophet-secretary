module

public import ProphetSeparation.WidthBarrier.Predictor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Embedding

/-!
# Read-once programs from fixed arrival schedules

`predictor_small` turns the dyadic estimate into a bound for polynomial width.
`Schedule` describes an exposed prefix with fixed observations and one earlier
endpoint for each pair straddling the current date.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WidthBarrier

open Finset Real
open scoped BigOperators

variable {m S : ℕ}


/-- A polynomial state budget, with one additional stopping state, makes the
absolute correlation sum at most `δ √m`. The exponent is `δ² / 64`. -/
theorem predictor_small (P : Program m (S + 1)) {δ : ℝ} (hδ : 0 < δ)
    (hm : 4 ≤ m) (hbig : 2 ≤ (m : ℝ) ^ (δ ^ 2 / 64))
    (hS : (S : ℝ) ≤ (m : ℝ) ^ (δ ^ 2 / 64)) :
    (∑ i, |P.corr i|) ≤ δ * √(m : ℝ) := by
  let J := Nat.log 2 m
  have hm' : 0 < (m : ℝ) := by positivity
  have hJ : 1 ≤ (J : ℝ) := by
    exact_mod_cast Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ m)
  have hlog : log m ≤ 2 * (J : ℝ) := by
    have hlt : (m : ℝ) ≤ 2 ^ (J + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
    have h := log_le_log hm' hlt
    rw [log_pow, Nat.cast_add, Nat.cast_one] at h
    have h₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith
  have hw : log (↑(S + 1 : ℕ) : ℝ) ≤ (δ ^ 2 / 64) * (2 * J) * 2 := by
    calc
      _ ≤ log (((m : ℝ) ^ (δ ^ 2 / 64)) ^ 2) := by
        apply log_le_log (by positivity)
        push_cast
        nlinarith
      _ = (δ ^ 2 / 64) * log m * 2 := by rw [log_pow, log_rpow hm']; push_cast; ring
      _ ≤ _ := by gcongr
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < J by linarith)
  calc
    _ ≤ _ := predictor P
    _ ≤ 8 * m * ((δ ^ 2 / 64) * (2 * J) * 2) := by gcongr
    _ ≤ (δ * √(m : ℝ)) ^ 2 * J := by
      rw [mul_pow, sq_sqrt hm'.le]
      nlinarith only [show 0 ≤ δ ^ 2 * m * (J : ℝ) by positivity]


/-- The observed prefix after the dates and marks are exposed, except for the
orientations of straddling pairs. A fixed observation uses no sign. A pair
uses the next sign in chronological order. A transition returning `none`
stops the controller permanently. -/
inductive Schedule (S : ℕ) where
  | start (initial : Fin S)
  | fixed (prior : Schedule S) (update : Fin S → Option (Fin S))
  | pair (prior : Schedule S) (update : Bool → Fin S → Option (Fin S))

namespace Schedule

/-- Number of pairs with one endpoint before the current date. -/
def count : Schedule S → ℕ
  | .start _ => 0
  | .fixed d _ => d.count
  | .pair d _ => d.count + 1

/-- Live controller state at the current decision. Theorems use tapes long enough
to supply every pair. Unused trailing signs do not affect the observation. -/
def run (x : Fin m → Bool) : Schedule S → Option (Fin S)
  | .start y => some y
  | .fixed d f => (run x d).bind f
  | .pair d f => if h : d.count < m then (run x d).bind (f (x ⟨d.count, h⟩)) else none

/-- Indicator of reaching the current decision and disagreeing with a fixed rule.
At a fixed current observation, disagreement is a Boolean test of the live state. -/
def disagreement (d : Schedule S) (test : Fin S → Bool) (x : Fin m → Bool) : ℝ :=
  if (d.run x).any test then 1 else 0

private lemma same_state {w : ℕ} (P Q : Program m w) (x : Fin m → Bool)
    (t : ℕ) (h₀ : P.start = Q.start) (h : ∀ i : Fin m, i.val < t → P.step i = Q.step i) :
    P.state x t = Q.state x t := by
  induction t with
  | zero => exact h₀
  | succ t ih =>
    rw [Program.state, Program.state]
    rw [ih (fun i hi ↦ h i (by omega))]
    split
    next ht => rw [h ⟨t, ht⟩ (Nat.lt_succ_self _)]
    rfl

private lemma padded {w : ℕ} (P : Program m w) (x : Fin m → Bool) {a t : ℕ}
    (hat : a ≤ t) (h : ∀ i : Fin m, a ≤ i.val → ∀ y z, P.step i y z = y) :
    P.state x t = P.state x a := by
  induction t, hat using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [Program.state]
    split
    next h' => rw [h ⟨t, h'⟩ ht, ih]
    exact ih

-- Keep the final string of fixed observations as a postprocessing map.
-- The next pair folds this map into its transition.
private lemma compile (d : Schedule S) (hm : d.count ≤ m) :
    ∃ (P : Program m (S + 1)) (post : Option (Fin S) → Option (Fin S)),
      post none = none ∧
      (∀ i z, P.step i 0 z = 0) ∧
      (∀ i : Fin m, d.count ≤ i.val → ∀ y z, P.step i y z = y) ∧
      ∀ x, d.run x = post (finSuccEquiv S (P.state x d.count)) := by
  induction d with
  | start y =>
    exact ⟨⟨y.succ, fun _ a _ ↦ a, fun _ ↦ 0, by simp⟩, id, rfl, fun _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl, fun _ ↦ (finSuccEquiv_succ y).symm⟩
  | fixed d f ih =>
    obtain ⟨P, post, hp, hstop, hpad, hrun⟩ := ih hm
    refine ⟨P, fun y ↦ (post y).bind f, by simp [hp], hstop, hpad, ?_⟩
    intro x
    rw [run, hrun, count]
  | pair d f ih =>
    rw [count] at hm
    obtain ⟨P, post, hp, hstop, hpad, hrun⟩ := ih (by omega)
    let Q : Program m (S + 1) := { P with
      step := fun i y z ↦ if i.val = d.count then
        (finSuccEquiv S).symm ((post (finSuccEquiv S y)).bind (f z))
        else P.step i y z }
    refine ⟨Q, id, rfl, ?_, ?_, ?_⟩
    · intro i z
      simp [Q, hp, hstop]
    · intro i hi y z
      rw [count] at hi
      simp [Q, show i.val ≠ d.count by omega, hpad i (by omega)]
    · intro x
      have he : Q.state x d.count = P.state x d.count :=
        same_state Q P x _ rfl (fun i hi ↦ by simp [Q, hi.ne])
      have ht : d.count < m := hm
      rw [run, count, Program.state, dite_eq_left ht, dite_eq_left ht, he, hrun]
      simp [Q]


/-- A width-`S+1` program on any sufficiently long tape computes twice the
disagreement indicator minus one. State zero is absorbing and the program
ignores all signs beyond the last straddler. -/
theorem program (d : Schedule S) (test : Fin S → Bool) (hm : d.count ≤ m) :
    ∃ P : Program m (S + 1), (∀ i z, P.step i 0 z = 0) ∧ P.out 0 = -1 ∧
      (∀ i : Fin m, d.count ≤ i.val → ∀ y z, P.step i y z = y) ∧
      ∀ x, P.eval x = 2 * d.disagreement test x - 1 := by
  obtain ⟨P, post, hp, hstop, hpad, hrun⟩ := d.compile hm
  let f (y : Fin (S + 1)) : ℝ := if (post (finSuccEquiv S y)).any test then 1 else -1
  have hf : ∀ y, |f y| ≤ 1 := by
    intro y
    unfold f
    split <;> simp
  let Q : Program m (S + 1) := { P with out := f, bound := hf }
  refine ⟨Q, hstop, by simp [Q, f, hp], hpad, ?_⟩
  intro x
  unfold Program.eval disagreement
  rw [same_state Q P x m rfl (fun _ _ ↦ rfl), padded P x hm hpad, hrun]
  change f _ = _
  unfold f
  split <;> norm_num

private lemma mean_bit (i : Fin m) : (𝔼 x, bit x i) = 0 := by
  let neg : (Fin m → Bool) → Fin m → Bool := fun x j ↦ !(x j)
  have hn : Function.Involutive neg := by intro x; funext j; simp [neg]
  have he := Fintype.expect_bijective neg hn.bijective (fun x ↦ -bit x i) (fun x ↦ bit x i)
    (by intro x; cases h : x i <;> simp [bit, neg, h])
  rw [expect_neg_distrib] at he
  linarith

private lemma corr_sum (P : Program m (S + 1)) (d : Schedule S) (test : Fin S → Bool)
    (he : ∀ x, P.eval x = 2 * d.disagreement test x - 1) (T : Finset (Fin m)) :
    2 * |𝔼 x, d.disagreement test x * (∑ i ∈ T, bit x i)| ≤ ∑ i, |P.corr i| := by
  have heq : 2 * (𝔼 x, d.disagreement test x * (∑ i ∈ T, bit x i)) =
      ∑ i ∈ T, P.corr i := by
    simp only [mul_sum, expect_sum_comm, Program.corr, he, sub_mul, one_mul, mul_assoc,
      expect_sub_distrib, ← mul_expect, mean_bit, sub_zero]
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, heq]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _)

private lemma run_append {a b : ℕ} (d : Schedule S) (x : Fin a → Bool) (y : Fin b → Bool)
    (ha : d.count ≤ a) : d.run (Fin.append x y) = d.run x := by
  induction d with
  | start => rfl
  | fixed d f ih => rw [run, run, ih ha]
  | pair d f ih =>
    have h : d.count < a := ha
    have h' : d.count < a + b := by omega
    rw [run, run, dite_eq_left h', dite_eq_left h, ih h.le]
    have he : (⟨d.count, h'⟩ : Fin (a + b)) = Fin.castAdd b ⟨d.count, h⟩ := rfl
    rw [he, Fin.append_left]

/-- Signed count of pending special labels minus pending partners among the
straddling pairs, weighted by survival and disagreement. Only actual pair signs
are averaged, including the empty input when there are no straddlers. -/
def imbalance (d : Schedule S) (test : Fin S → Bool) : ℝ :=
  𝔼 x : Fin d.count → Bool, d.disagreement test x * (∑ i, bit x i)

/-- The discrepancy vanishes if the current date straddles no pair. -/
theorem imbalance_zero (d : Schedule S) (test : Fin S → Bool) (h : d.count = 0) :
    d.imbalance test = 0 := by
  unfold imbalance
  have : IsEmpty (Fin d.count) := by rw [h]; infer_instance
  simp

private lemma pad_imbalance (d : Schedule S) (test : Fin S → Bool) (b : ℕ) :
    d.imbalance test = 𝔼 x : Fin (d.count + b) → Bool,
      d.disagreement test x * (∑ i ∈ (univ : Finset (Fin d.count)).map (Fin.castAddEmb b),
        bit x i) := by
  let F (x : Fin d.count → Bool) := d.disagreement test x * (∑ i, bit x i)
  have h : d.imbalance test =
      𝔼 xy : (Fin d.count → Bool) × (Fin b → Bool), F xy.1 := by
    rw [← univ_product_univ, expect_product]
    simp [imbalance, F]
  rw [h]
  apply Fintype.expect_equiv (Fin.appendEquiv d.count b)
  rintro ⟨x, y⟩
  simp only [F, Fin.appendEquiv, Equiv.coe_fn_mk, disagreement, run_append d x y le_rfl,
    sum_map, Fin.castAddEmb_apply, bit, Fin.append_left]

/-- The exposed schedule contributes at most half the level-one correlation
bound for a width-`S+1` program padded to `m` bits. -/
theorem imbalance_le (d : Schedule S) (test : Fin S → Bool) (hm : d.count ≤ m) :
    ∃ P : Program m (S + 1), 2 * |d.imbalance test| ≤ ∑ i, |P.corr i| := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨P, _, _, _, he⟩ := d.program test (show d.count ≤ d.count + b by omega)
  refine ⟨P, ?_⟩
  rw [pad_imbalance d test b]
  exact corr_sum P d test he _

/-- The bound for a polynomial number of live states on every exposed schedule. -/
theorem imbalance_small (d : Schedule S) (test : Fin S → Bool) (hd : d.count ≤ m)
    {δ : ℝ} (hδ : 0 < δ) (hm : 4 ≤ m) (hbig : 2 ≤ (m : ℝ) ^ (δ ^ 2 / 64))
    (hS : (S : ℝ) ≤ (m : ℝ) ^ (δ ^ 2 / 64)) :
    |d.imbalance test| ≤ δ * √(m : ℝ) / 2 := by
  obtain ⟨P, h⟩ := d.imbalance_le test hd
  linarith only [h, predictor_small P hδ hm hbig hS]

end Schedule

end ProphetSeparation.WidthBarrier
