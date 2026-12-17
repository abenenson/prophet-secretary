module

public import ProphetSeparation.Upper.Index
public import ProphetSeparation.Upper.Cubic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer checks on cubic controls

`Grid.trace_of_check` proves the soundness of the segment verifier. Time widths
are multiples of three grid units, making both interior time controls integral.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Upper

/-- One segment. Its starting point comes from the preceding segment. -/
structure Row where
  n : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

namespace Grid

variable (G : Grid)

/-- Exact integer form of the four derivative inequalities. -/
def four (h a b c d f₀ f₁ f₂ f₃ : ℕ) : Bool :=
  let M := G.den * G.S^2
  h*f₀ + (3*a)*M ≤ (3*b)*M &&
  h*f₁ + (a+b)*M ≤ (2*c)*M &&
  h*f₂ + (2*b)*M ≤ (c+d)*M &&
  h*f₃ + (3*c)*M ≤ (3*d)*M

/-- Joint check of both state increments. -/
def segment (s a v : ℕ) (r : Row) : Bool :=
  0 < r.n &&
  G.four (3*r.n) a r.b r.c r.d
    (G.rhs G.S a 0) (G.rhs G.S r.b 0) (G.rhs G.S r.c 0) (G.rhs G.S r.d 0) &&
  G.four (3*r.n) v r.x r.y r.z
    (G.rhs s v (max G.base a))
    (G.rhs (s+r.n) r.x (max G.base r.b))
    (G.rhs (s+2*r.n) r.y (max G.base r.c))
    (G.rhs (s+3*r.n) r.z (max G.base r.d))

/-- Replay a chunk and check its outgoing time and both states. -/
def check (G : Grid) (t b z : ℕ) : ℕ → ℕ → ℕ → List Row → Bool
  | s, a, v, [] => s == t && a == b && v == z
  | s, a, v, r :: rs => G.segment s a v r && G.check t b z (s+3*r.n) r.d r.z rs

/-- Controls encoded in grid units. -/
def controls (a b c d : ℕ) : Cubic :=
  ⟨unit G.S a, unit G.S b, unit G.S c, unit G.S d⟩

variable {G : Grid}

theorem four_sound {h a b c d f₀ f₁ f₂ f₃ : ℕ}
    (hg : G.good = true) (hc : G.four h a b c d f₀ f₁ f₂ f₃ = true) :
    (G.controls a b c d).checks (unit G.S h)
      (f₀ / ((G.den : ℝ) * G.S^2)) (f₁ / ((G.den : ℝ) * G.S^2))
      (f₂ / ((G.den : ℝ) * G.S^2)) (f₃ / ((G.den : ℝ) * G.S^2)) := by
  obtain ⟨hs, hd⟩ := (good_iff.mp hg).1
  simp only [four, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨e₀, e₁⟩, e₂⟩, e₃⟩ := hc
  have h₀ := (Nat.cast_le (α := ℝ)).mpr e₀
  have h₁ := (Nat.cast_le (α := ℝ)).mpr e₁
  have h₂ := (Nat.cast_le (α := ℝ)).mpr e₂
  have h₃ := (Nat.cast_le (α := ℝ)).mpr e₃
  push_cast at h₀ h₁ h₂ h₃
  simp only [controls, Cubic.checks, unit]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> linarith only [h₀, h₁, h₂, h₃]

private theorem unit_max (S m n : ℕ) : max (unit S m) (unit S n) = unit S (max m n) := by
  rcases le_total m n with h | h
  · rw [max_eq_right h, max_eq_right (unit_mono h)]
  · rw [max_eq_left h, max_eq_left (unit_mono h)]

private theorem rhs_solo (hg : G.good = true) (x : ℕ) :
    gain (G.profile hg).p (G.profile hg).vs 1 (unit G.S x) =
      (G.rhs G.S x 0 : ℝ) / (G.den * (G.S : ℝ)^2) := by
  have hs := (good_iff.mp hg).1.1
  simpa [unit, Nat.ne_of_gt hs] using G.rhs_eq hg G.S x 0

private theorem rhs_live (hg : G.good = true) (s y a : ℕ) :
    gain (G.profile hg).p (G.profile hg).vs (unit G.S s) (unit G.S y) +
      max (G.profile hg).a (unit G.S a) =
        (G.rhs s y (max G.base a) : ℝ) / (G.den * (G.S : ℝ)^2) := by
  change _ + max (unit G.S G.base) _ = _
  rw [unit_max, G.rhs_eq hg]

theorem segment_sound {s a v : ℕ} {r : Row}
    (hg : G.good = true) (hc : G.segment s a v r = true) :
    Trace (G.profile hg) (unit G.S s) (unit G.S a) (unit G.S v)
      (unit G.S (s+3*r.n)) (unit G.S r.d) (unit G.S r.z) := by
  simp only [segment, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hn, ha⟩, hy⟩ := hc
  have hs := (good_iff.mp hg).1.1
  have hh : 0 < unit G.S (3*r.n) := by unfold unit; positivity
  rw [unit_add]
  apply Trace.single (q := G.controls a r.b r.c r.d) (r := G.controls v r.x r.y r.z) hh
  have e₁ : unit G.S s + unit G.S (3*r.n) / 3 = unit G.S (s+r.n) := by
    simp only [unit]; push_cast; ring
  have e₂ : unit G.S s + 2 * unit G.S (3*r.n) / 3 = unit G.S (s+2*r.n) := by
    simp only [unit]; push_cast; ring
  constructor
  · simpa only [controls, rhs_solo hg] using four_sound hg ha
  · simp only [controls, e₁, e₂, ← unit_add, rhs_live hg]
    exact four_sound hg hy

/-- A passing test produces a path from the specified initial values
to the exact specified terminal values. -/
theorem trace_of_check (hg : G.good = true) {s a v t b z : ℕ} {rs : List Row}
    (hc : G.check t b z s a v rs = true) :
    Trace (G.profile hg) (unit G.S s) (unit G.S a) (unit G.S v)
      (unit G.S t) (unit G.S b) (unit G.S z) := by
  induction rs generalizing s a v with
  | nil =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
    exact Trace.refl _ _ _ _
  | cons r rs ih =>
    rw [check, Bool.and_eq_true] at hc
    exact (segment_sound hg hc.1).trans (ih hc.2)

end Grid

end ProphetSeparation.Upper
