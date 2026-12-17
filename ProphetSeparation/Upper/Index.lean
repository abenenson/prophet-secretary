module

public import ProphetSeparation.Upper.Witness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact integer evaluation of the stream gain

Each internal node records a separating price, the number of leaves in its right
subtree and their sum. A gain query needs to visit only one child. The theorem
`Index.excess_eq` proves the evaluation rule for any validated tree.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Upper

/-- Nonempty binary index of scaled prices. -/
inductive Index where
  | leaf (v : ℕ)
  | branch (pivot count amount : ℕ) (left right : Index)

namespace Index

/-- Price list in increasing order. -/
def prices : Index → List ℕ
  | leaf v => [v]
  | branch _ _ _ l r => l.prices ++ r.prices

/-- Check the separating prices, range constraints and cached counts and amounts. -/
def valid : Index → ℕ → ℕ → Bool
  | leaf v, lo, hi => lo ≤ v && v ≤ hi
  | branch p n s l r, lo, hi =>
    l.valid lo p && r.valid p hi && r.prices.length == n && r.prices.sum == s

/-- Sum of nonnegative parts in integer units. -/
def excess : Index → ℕ → ℕ → ℕ
  | leaf v, w, y => w * v - y
  | branch p n s l r, w, y =>
    if w * p ≤ y then r.excess w y else l.excess w y + (w * s - y * n)

variable {T : Index} {l u : ℕ}

theorem valid_bounds (h : T.valid l u = true) : l ≤ u ∧ ∀ v ∈ T.prices, l ≤ v ∧ v ≤ u := by
  induction T generalizing l u with
  | leaf v =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.trans h.2, by simpa [prices]⟩
  | branch p n s a b ha hb =>
    simp only [valid, Bool.and_eq_true] at h
    obtain ⟨hl, ha⟩ := ha h.1.1.1
    obtain ⟨hu, hb⟩ := hb h.1.1.2
    refine ⟨hl.trans hu, fun v hv ↦ ?_⟩
    rcases List.mem_append.mp hv with hx | hx
    · exact ⟨(ha v hx).1, (ha v hx).2.trans hu⟩
    · exact ⟨hl.trans (hb v hx).1, (hb v hx).2⟩

private theorem high_sum (vs : List ℕ) (w y : ℕ) (h : ∀ v ∈ vs, y ≤ w * v) :
    (vs.map (fun v ↦ w * v - y)).sum + y * vs.length = w * vs.sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hv := h v List.mem_cons_self
    have hs := ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- The query computes the full sum even at an exact tie. -/
theorem excess_eq (h : T.valid l u = true) (w y : ℕ) :
    T.excess w y = (T.prices.map (fun v ↦ w * v - y)).sum := by
  induction T generalizing l u with
  | leaf v => simp [excess, prices]
  | branch p n s a b ha hb =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hl, hr⟩, rfl⟩, rfl⟩ := h
    rw [prices, List.map_append, List.sum_append, excess]
    split
    · next e =>
      have he : (a.prices.map (fun v ↦ w * v - y)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
        exact Nat.sub_eq_zero_of_le ((Nat.mul_le_mul_left w
          ((valid_bounds hl).2 v hv).2).trans e)
      rw [he, zero_add, hb hr]
    · next e =>
      have he := high_sum b.prices w y fun v hv ↦
        (le_of_not_ge e).trans (Nat.mul_le_mul_left w ((valid_bounds hr).2 v hv).1)
      rw [ha hl, ← he, Nat.add_sub_cancel]

end Index

/-- Convert nonnegative integer units to a real quantity. -/
def unit (S n : ℕ) : ℝ := n / (S : ℝ)

theorem unit_mono {m n S : ℕ} (h : m ≤ n) : unit S m ≤ unit S n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem unit_add (S n k : ℕ) : unit S (n+k) = unit S n + unit S k := by
  simp [unit, add_div]

private theorem ordered_append {a b c : ℝ} {xs ys : List ℝ} (h : Ordered b a xs)
    (g : Ordered c b ys) : Ordered c a (xs ++ ys) := by
  induction xs generalizing a with
  | nil =>
    change a ≤ b at h
    cases ys with
    | nil => exact h.trans g
    | cons v vs => exact ⟨h.trans g.1, g.2⟩
  | cons v vs ih => exact ⟨h.1, ih h.2⟩

namespace Index

variable {T : Index} {l u S : ℕ}

theorem ordered (h : T.valid l u = true) (S : ℕ) :
    Ordered (unit S u) (unit S l) (T.prices.map (unit S)) := by
  induction T generalizing l u with
  | leaf v =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨unit_mono h.1, unit_mono h.2⟩
  | branch p n s a b ha hb =>
    simp only [valid, Bool.and_eq_true] at h
    rw [prices, List.map_append]
    exact ordered_append (ha h.1.1.1) (hb h.1.1.2)

private theorem total_scaled (vs : List ℕ) (w y S : ℕ) (hs : 0 < S) :
    total (fun v ↦ max (unit S w * v - unit S y) 0) (vs.map (unit S)) =
      ((vs.map (fun v ↦ w * v - y * S)).sum : ℝ) / S^2 := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    rw [List.map_cons, total, ih, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    congr 1
    have e : unit S w * unit S v - unit S y =
        ((w * v : ℕ) - (y * S : ℕ) : ℝ) / S^2 := by
      unfold unit
      push_cast
      field_simp
    rw [e]
    rcases le_total (y*S) (w*v) with h | h
    · rw [Nat.cast_sub h, max_eq_left (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))
        (by positivity))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div,
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h))
          (by positivity))]

theorem total_eq (h : T.valid l u = true) (hs : 0 < S) (w y : ℕ) :
    total (fun v ↦ max (unit S w * v - unit S y) 0) (T.prices.map (unit S)) =
      (T.excess w (y * S) : ℝ) / S^2 := by
  rw [excess_eq h, total_scaled _ _ _ S hs]

end Index

/-- Integer parameters for both certificates. The price and trajectory scales
are the same. The common rate is `num / den`. -/
structure Grid where
  S : ℕ
  base : ℕ
  num : ℕ
  den : ℕ
  tree : Index

namespace Grid

variable (G : Grid)

/-- Validate a grid once, independently of the number of queries. -/
def good : Bool :=
  0 < G.S && 0 < G.den && G.tree.valid G.base (3 * G.S / 2) &&
    2 * G.tree.prices.length * G.num ≤ G.den

variable {G}

theorem good_iff : G.good = true ↔ (0 < G.S ∧ 0 < G.den) ∧
    G.tree.valid G.base (3 * G.S / 2) = true ∧
    2 * G.tree.prices.length * G.num ≤ G.den := by
  simp [good, and_assoc]

variable (G)

/-- The finite profile specified by a checked grid. -/
def profile (hg : G.good = true) : Profile where
  a := unit G.S G.base
  p := unit G.den G.num
  vs := G.tree.prices.map (unit G.S)
  base := by unfold unit; positivity
  rate := by unfold unit; positivity
  ordered := by
    obtain ⟨⟨hs, _⟩, ht, _⟩ := good_iff.mp hg
    have h : unit G.S (3 * G.S / 2) ≤ 3 / 2 := by
      have hn : 3 * G.S / 2 * 2 ≤ 3 * G.S := Nat.div_mul_le_self _ _
      unfold unit
      rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_comm (3 : ℝ)]
      exact_mod_cast hn.trans_eq (Nat.mul_comm 3 _)
    simpa using ordered_append (Index.ordered ht G.S) (ys := []) h
  sparse := by
    obtain ⟨⟨_, hd⟩, _, hn⟩ := good_iff.mp hg
    rw [List.length_map, unit, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have e : (2 : ℝ) * G.tree.prices.length * G.num ≤ G.den := by exact_mod_cast hn
    linarith

/-- Gain plus an additive term, on scale `den * S^2`. -/
def rhs (w y b : ℕ) : ℕ :=
  (w + b) * G.den * G.S + G.num * G.tree.excess w (y * G.S)

/-- Exact evaluation of the right-hand side at a scaled control point. -/
theorem rhs_eq (hg : G.good = true) (w y b : ℕ) :
    gain (G.profile hg).p (G.profile hg).vs (unit G.S w) (unit G.S y) + unit G.S b =
      (G.rhs w y b : ℝ) / (G.den * (G.S : ℝ)^2) := by
  obtain ⟨⟨hs, hd⟩, ht, _⟩ := good_iff.mp hg
  simp only [gain, profile, Index.total_eq ht hs]
  unfold rhs unit
  push_cast
  field_simp
  ring

end Grid

end ProphetSeparation.Upper
