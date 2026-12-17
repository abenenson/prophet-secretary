module

public import ProphetSeparation.Barrier.Arc
public import ProphetSeparation.Upper.Check
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verification of the scalar upper functions

Each record certifies one interval of possible cutoff lengths. The function
is continuous at the cutoff and at every cubic join. `cover_sound` combines
the integer endpoint checks into a bound for every real cutoff length.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Barrier

open Upper

/-- Width in thirds, then the three successive scalar controls. -/
structure Step where
  n : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

/-- One interval, with its left endpoint supplied by the preceding record. -/
structure Cell where
  u : ℕ
  initial : ℕ
  last : ℕ
  steps : List Step

/-- Select a phase and verify the four control inequalities. -/
def segment (G : Grid) (l s x : ℕ) (r : Step) : Bool :=
  let before := decide (s < l)
  let w := if before then G.S - l + s else G.S
  let d := if before then r.n else 0
  let b := if before then G.base else 0
  0 < r.n && (s+3*r.n ≤ l || l ≤ s) &&
  G.four (3*r.n) x r.b r.c r.d
    (G.rhs w x b) (G.rhs (w+d) r.b b)
    (G.rhs (w+2*d) r.c b) (G.rhs (w+3*d) r.d b)

/-- Replay scalar controls from the given starting state to unit time. -/
def check (G : Grid) (l y : ℕ) : ℕ → ℕ → List Step → Bool
  | s, x, [] => s == G.S && x == y
  | s, x, r :: rs => segment G l s x r && check G l y (s+3*r.n) r.d rs

/-- Check the endpoints and the reserve covering the whole cell width. -/
def accept (G : Grid) (M l : ℕ) (c : Cell) : Bool :=
  l ≤ c.u && c.u ≤ G.S && G.base * (c.u - l) ≤ c.initial * G.S &&
  c.last ≤ M && check G l c.last 0 c.initial c.steps

/-- Check contiguous coverage between two specified endpoints. -/
def cover (G : Grid) (M t : ℕ) : ℕ → List Cell → Bool
  | s, [] => s == t
  | s, c :: cs => accept G M s c && cover G M t c.u cs

variable {G : Grid} {l s t M x y : ℕ} {r : Step}

private theorem unit_three (S n : ℕ) : unit S (3*n) = 3*unit S n := by
  unfold unit
  push_cast
  ring

private theorem unit_two (S n : ℕ) : unit S (2*n) = 2*unit S n := by
  unfold unit
  push_cast
  ring

private theorem unit_self (hg : G.good = true) : unit G.S G.S = 1 :=
  div_self (Nat.cast_ne_zero.mpr (Grid.good_iff.mp hg).1.1.ne')

theorem segment_sound (hg : G.good = true) (hl : l ≤ G.S)
    (hc : segment G l s x r = true) :
    Piece (G.profile hg) (unit G.S l) (unit G.S s) (unit G.S x)
      (unit G.S (s+3*r.n)) (unit G.S r.d) := by
  let w := if s < l then G.S - l + s else G.S
  let d := if s < l then r.n else 0
  let b := if s < l then G.base else 0
  simp only [segment, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hn, ht⟩, hf⟩ := hc
  have hs := (Grid.good_iff.mp hg).1.1
  have hp : 0 < unit G.S r.n := by unfold unit; positivity
  rw [unit_add, unit_three]
  refine Piece.cubic (q := G.controls x r.b r.c r.d) (w := unit G.S w)
    (d := unit G.S d) (b := unit G.S b) hp ?_ ?_
  · by_cases h : s < l
    · left
      have he := unit_mono (S := G.S) (ht.resolve_right (not_le.mpr h))
      rw [unit_add, unit_three] at he
      refine ⟨he, ?_, by simp [d, h], by simp [b, h, Grid.profile]⟩
      simp only [w, ite_eq_left h, unit_add]
      have he' : unit G.S (G.S - l) = unit G.S G.S - unit G.S l := by
        simp [unit, Nat.cast_sub hl, sub_div]
      rw [he', unit_self hg]
    · right
      exact ⟨unit_mono (le_of_not_gt h), by simp [w, h, unit_self hg],
        by simp [d, h, unit], by simp [b, h, unit]⟩
  · simp only [Grid.controls, ← unit_three, ← unit_two, ← unit_add, G.rhs_eq hg]
    exact Grid.four_sound hg hf

theorem check_sound (hg : G.good = true) (hl : l ≤ G.S) {rs : List Step}
    (hc : check G l y s x rs = true) :
    Piece (G.profile hg) (unit G.S l) (unit G.S s) (unit G.S x) 1 (unit G.S y) := by
  induction rs generalizing s x with
  | nil =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [unit_self hg]
    exact Piece.refl _ _ _ _
  | cons r rs ih =>
    rw [check, Bool.and_eq_true] at hc
    exact (segment_sound hg hl hc.1).trans (ih hc.2)

/-- The set of cutoff parameters certified with final value at most `m`. -/
def Covered (D : Profile) (m b : ℝ) : Prop :=
  ∃ l u, ∃ P : Bound D.a l u (gain D.p D.vs), b ∈ Set.Icc l u ∧ P.Y 1 ≤ m

/-- All the real parameters in one closed interval are covered. -/
theorem accept_sound (hg : G.good = true) {c : Cell} (hc : accept G M l c = true)
    {b : ℝ} (hb : b ∈ Set.Icc (unit G.S l) (unit G.S c.u)) :
    Covered (G.profile hg) (unit G.S M) b := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h₁, h₂⟩, hi⟩, hf⟩, hr⟩ := hc
  have hl := h₁.trans h₂
  have hs := (Grid.good_iff.mp hg).1.1
  have hp := check_sound hg hl hr
  rw [show unit G.S 0 = 0 by simp [unit]] at hp
  have hu : unit G.S l ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold unit; positivity, (unit_mono hl).trans_eq (unit_self hg)⟩
  have hv : (G.profile hg).a * (unit G.S c.u - unit G.S l) ≤ unit G.S c.initial := by
    have he := (Nat.cast_le (α := ℝ)).mpr hi
    rw [Nat.cast_mul, Nat.cast_sub h₁, Nat.cast_mul] at he
    change unit G.S G.base * _ ≤ _
    unfold unit
    field_simp
    linarith
  obtain ⟨P, he⟩ := hp.to_bound hu hv (by unfold unit; positivity)
  exact ⟨_, _, P, hb, he.trans_le (unit_mono hf)⟩

/-- Closed-interval coverage, suitable for chaining blocks of data. -/
def Span (G : Grid) (hg : G.good = true) (M s t : ℕ) : Prop :=
  ∀ b ∈ Set.Icc (unit G.S s) (unit G.S t), Covered (G.profile hg) (unit G.S M) b

theorem Span.trans {hg : G.good = true} {r : ℕ}
    (p : Span G hg M s t) (q : Span G hg M t r) : Span G hg M s r := by
  intro b hb
  rcases le_total b (unit G.S t) with h | h
  · exact p _ ⟨hb.1, h⟩
  · exact q _ ⟨h, hb.2⟩

/-- A passing block with increasing endpoints checks the entire closed interval. -/
theorem cover_sound (hg : G.good = true) {cs : List Cell} (hc : cover G M t s cs = true)
    (hst : s < t) : Span G hg M s t := by
  induction cs generalizing s with
  | nil =>
    simp only [cover, beq_iff_eq] at hc
    exact (hst.ne hc).elim
  | cons c cs ih =>
    rw [cover, Bool.and_eq_true] at hc
    intro b hb
    by_cases h : b ≤ unit G.S c.u
    · exact accept_sound hg hc.1 ⟨hb.1, h⟩
    · have h' : c.u < t := lt_of_not_ge fun e ↦ h (hb.2.trans (unit_mono e))
      exact ih hc.2 h' b ⟨le_of_not_ge h, hb.2⟩

/-- A complete cover of all cutoff lengths bounds every first-eligible rule. -/
theorem span_reward {hg : G.good = true} {N : ℕ} {K : ℝ} (hN : 0 < N) (hK : 2 ≤ K)
    (hs : Span G hg M 0 G.S) (g : FirstEligible (N+1)) :
    reward ((G.profile hg).witness hN hK) (first g) ≤
      unit G.S M + (1 / N) * (unit G.S G.base + unit G.S M + 4) := by
  refine uniform hN hK ?_ g
  unfold Span at hs
  rw [unit_self hg, show unit G.S 0 = 0 by simp [unit]] at hs
  intro b hb
  obtain ⟨l, u, P, hp, h⟩ := hs b hb
  refine ⟨l, u, P, hp, add_le_add h (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  rw [Bound.cost, mul_one]
  exact add_le_add (add_le_add le_rfl h) le_rfl

end ProphetSeparation.Barrier
