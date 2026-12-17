module

public import ProphetSeparation.WindowStrong.Certificate
public import ProphetSeparation.Chain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Tangent minorants for the canonical chain

The chain consists of one possibly partial step, then full steps of
size 0.18. Its slope is a sum of rational convex functions. We compare
each summand directly with its tangent by clearing denominators.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset


/-- Slope of the raw cost at residual `r` for a step of size `b`. -/
def edge (r b : ℝ) := b / (r * (1 - 0.36*b))

/-- Slope from a sequence of `k` full steps. -/
def blocks (r : ℝ) (k : ℕ) := ∑ i ∈ range k, edge (r - i*0.18) 0.18

end ProphetSeparation.WindowStrong

namespace ProphetSeparation.WindowStrong.Certificate

/-- Evaluate a rational line anchored at integer coordinate `a`, at fraction `x`. -/
def Line.eval (l : Line) (a : ℕ) (x : ℝ) :=
  ((l.v : ℝ) + l.slope * (scale*x-a)) / l.den

variable {k a : ℕ} {x : ℝ}

private theorem start (ha : a ≤ scale) (hx : x ≤ 1) :
    0 < (tangent 0 a).den ∧ (tangent 0 a).eval a x ≤ edge 1 x := by
  have hr : 9*a < 25*scale := by unfold scale at *; omega
  constructor
  · simp only [tangent]
    exact pow_pos (Nat.sub_pos_of_lt hr) _
  simp only [Line.eval, tangent, edge]
  have hp : 0 < (↑(25 * scale - 9 * a) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  push_cast [Nat.cast_sub hr.le] at hp ⊢
  rw [div_le_div_iff₀ (pow_pos hp _) (by linarith only [hx])]
  linarith only [sq_nonneg ((scale : ℝ)*x-a)]

private theorem update (l : Line) (hl : 0 < l.den) {r : ℕ} (hr : 0 < r) :
    let e := 1169 * r^2
    let l' : Line := ⟨l.v * e + l.den * 225 * scale * r,
        l.slope * e + l.den * 225 * scale, l.den * e⟩
    0 < l'.den ∧ l'.eval a x = l.eval a x +
      (225*(scale : ℝ)*r + 225*scale*(scale*x-a))/(1169*(r : ℝ)^2) := by
  dsimp only [Line.eval]
  constructor
  · positivity
  push_cast
  field_simp
  ring

private theorem reciprocal (ha : a + block*(k+1) ≤ scale) (hx : x + (k+1:ℕ)*0.18 ≤ 1) :
    let r := scale - a - block*k
    (225*(scale : ℝ)*r + 225*scale*(scale*x-a))/(1169*(r : ℝ)^2) ≤
      edge (1-x-k*0.18) 0.18 := by
  have hl : block*k < scale-a := by unfold block scale at *; omega
  have hp : 0 < (↑(scale - a - block*k) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hl
  dsimp only [edge]
  push_cast at hx
  rw [div_le_div_iff₀ (by positivity) (by linarith only [hx])]
  have hm : a ≤ scale := by omega
  push_cast [Nat.cast_sub hl.le, Nat.cast_sub hm]
  unfold block scale
  push_cast
  linarith only [sq_nonneg (100000000*x-a)]

theorem minorant (ha : a + block*k ≤ scale) (hx : x + k*0.18 ≤ 1) :
    0 < (tangent k a).den ∧
    (tangent k a).eval a x ≤ edge 1 x + blocks (1-x) k := by
  induction k with
  | zero =>
    simpa [blocks] using start (a := a) (x := x) (by simpa using ha) (by simpa using hx)
  | succ k ih =>
    have hr : 0 < scale-a-block*k := by unfold block scale at *; omega
    have ht := ih (by rw [Nat.mul_succ] at ha; omega) (by push_cast at hx; linarith only [hx])
    have he := update (a := a) (x := x) (tangent k a) ht.1 hr
    rw [tangent]
    refine ⟨he.1, he.2.le.trans ?_⟩
    rw [blocks, Finset.sum_range_succ, ← add_assoc]
    exact add_le_add ht.2 (reciprocal ha hx)

/-- Reciprocal upper bound at knot `j`. -/
def bound (j : ℕ) : ℝ := height j / (scale : ℝ)

/-- Survival estimate obtained from a single tangent. -/
def estimate (k a j : ℕ) (x : ℝ) :=
  bound j * (1 - 0.7224 + 0.7224 *
    (1 - k*0.18 - x + (j:ℝ)/64 * (tangent k a).eval a x))

variable {u l j : ℕ}

private theorem endpoint (hu : u + block*k ≤ scale) (ha : 0 < (tangent k a).den)
    (he : test k a u j = true) : 0.7224 ≤ estimate k a j (u / (scale:ℝ)) := by
  have hl : block*k ≤ scale-u := by omega
  have hn : u ≤ scale := by omega
  simp only [test, decide_eq_true_eq] at he
  have hr := (Nat.cast_le (α := ℝ)).mpr he
  push_cast [Nat.cast_sub hl, Nat.cast_sub hn] at hr
  unfold estimate bound Line.eval
  unfold scale block at hr
  unfold scale
  push_cast at hr ⊢
  field_simp
  linarith only [hr]

private theorem interior {z y : ℝ} (hz : z ≤ x) (hy : x ≤ y)
    (hl : 0.7224 ≤ estimate k a j z) (hu : 0.7224 ≤ estimate k a j y) :
    0.7224 ≤ estimate k a j x := by
  rcases (hz.trans hy).eq_or_lt with h | h
  · rwa [le_antisymm hz (hy.trans h.ge)] at hl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  have hs : (y-z) * estimate k a j x =
      (y-x) * estimate k a j z + (x-z) * estimate k a j y := by
    unfold estimate Line.eval
    ring
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hz)]

private theorem cover (k : ℕ) (m : ℕ) (hl : (node k 0 : ℝ) / scale ≤ x)
    (hu : x ≤ (node k (m+1) : ℝ) / scale) :
    ∃ i ≤ m, (node k i : ℝ) / scale ≤ x ∧ x ≤ (node k (i+1) : ℝ) / scale := by
  induction m with
  | zero => exact ⟨0, le_rfl, hl, hu⟩
  | succ m ih =>
    rcases le_total x ((node k (m+1) : ℝ) / scale) with h | h
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hi, h'⟩
    exact ⟨m+1, le_rfl, h, hu⟩

theorem bound_nn (j : ℕ) : 0 ≤ bound j := by unfold bound; positivity

/-- A single bound on each canonical chain, uniformly over the partial step. -/
theorem certified (hj : j ≤ 64) (hk : k ≤ 5) (hx : x ∈ Set.Icc (0:ℝ) 0.18)
    (hs : x + k*0.18 ≤ 1) :
    0.7224 ≤ bound j * (1 - 0.7224 + 0.7224 *
      (1 - k*0.18 - x + (j:ℝ)/64 * (edge 1 x + blocks (1-x) k))) := by
  have hcheck := checked
  simp only [check, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    interval] at hcheck
  obtain ⟨⟨hl, hu⟩, h⟩ := hcheck k (by omega)
  have h0 : (node k 0 : ℝ)/scale ≤ x := by simpa [hl] using hx.1
  have h4 : x ≤ (node k 4 : ℝ)/scale := by
    have he : block*k ≤ scale := by unfold block scale; omega
    rw [hu, Nat.cast_min, Nat.cast_sub he, le_div_iff₀ (by unfold scale; norm_num)]
    unfold block scale
    push_cast
    exact le_min (by linarith only [hx.2]) (by linarith only [hs])
  obtain ⟨i, hi, he, he'⟩ := cover k 3 h0 h4
  obtain ⟨⟨hla, hau, hus⟩, hj'⟩ := h i (by omega)
  obtain ⟨ht, ht'⟩ := hj' j (by omega)
  have hm := minorant (a := anchor k i) (by omega) hs
  have hin := interior he he' (endpoint (by omega) hm.1 ht) (endpoint hus hm.1 ht')
  refine hin.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hm.2 (by positivity))) (by norm_num))) (bound_nn j))

end ProphetSeparation.WindowStrong.Certificate
