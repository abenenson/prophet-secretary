module

public import ProphetSeparation.Online.Phase.Fiber
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A measured cell of a nested reset

Input marks, grid endpoints and the supplied child table share the unit 1/d.
Each row of the grid gives the right endpoint and the individual CDF counts
at the left endpoint, with common probability denominator q. This encoding
allows ties and zero marks. The normalization is the integrated product tail.
The association list stores one row per feasible represented intersection.
Scanning it fuses enumeration and lookup. Neither the population slice nor
the overflowing part of the child table is materialized.

The uniform-flag compiler uses the measured arithmetic and product-tail
scale. The nested reset is a separate reusable algorithm. Its binomial
loops do not enter the uniform-flag compilation cost.

The executable uses nonnegative binary integers and writes an unreduced
numerator and denominator. A register read, loop control or arithmetic
instruction costs one visit charged at the square of its widest input or
output length, counting one extra bit for framing. List traversal is fused
with the read or arithmetic at each cons, with a final literal for nil.
A key is a duplicate-free list of labels below n. The intersection test,
equality, cardinalities, row access and subtractions use a padded block of
8(n+1)² word visits per row (linear membership scans), plus 4(n+1) for the
old key. Binomials use three explicit factorial loops and integer division.
Writing a pair charges a zero test and two writes. Accounting fields are
instrumentation, excluded from the simulated data. This model measures the
cell computation on the supplied encodings. It does not price construction
of the input tables or give a machine simulation.
-/

@[expose] public section
namespace ProphetSeparation.EPTAS
open Finset Online.Phase

structure Bill where
  visits : ℕ
  peak : ℕ
  charge : ℕ
  priced : charge ≤ visits * peak ^ 2

def batch (k w : ℕ) : Bill := ⟨k, w, k * w ^ 2, le_rfl⟩

def Bill.seq (a b : Bill) : Bill :=
  ⟨a.visits + b.visits, max a.peak b.peak, a.charge + b.charge, by
    rw [add_mul]
    apply add_le_add (a.priced.trans _) (b.priced.trans _)
    · gcongr
      exact le_max_left _ _
    · gcongr
      exact le_max_right _ _⟩

structure Reg where
  val : ℕ
  bill : Bill

/-- The number of magnitude bits in a data register. -/
@[simp] def bitLength (n : ℕ) := n.size

/-- Use the integer logarithm when evaluating the instrumentation on wide words. -/
def bitLengthFast (n : ℕ) := if n = 0 then 0 else n.log2 + 1

@[csimp] theorem bitLength_eq : bitLength = bitLengthFast := by
  funext n
  unfold bitLength bitLengthFast
  by_cases h : n = 0
  · simp [h]
  rw [ite_eq_right h]
  exact le_antisymm (Nat.size_le.mpr ((Nat.log2_lt h).mp (Nat.lt_succ_self _)))
    (Nat.lt_size.mpr (Nat.log2_self_le h))

def readNat (a : ℕ) : Reg := ⟨a, batch 1 (bitLength a + 1)⟩

def op (f : ℕ → ℕ → ℕ) (a b : Reg) : Reg :=
  let c := f a.val b.val
  let w := max (max (bitLength a.val) (bitLength b.val)) (bitLength c) + 1
  ⟨c, (a.bill.seq b.bill).seq (batch 1 w)⟩

def Reg.before (b : Bill) (a : Reg) : Reg := ⟨a.val, b.seq a.bill⟩

structure Fraction where
  num : ℕ
  den : ℕ
  bill : Bill

noncomputable def Fraction.real (f : Fraction) : ℝ := (f.num : ℝ) / f.den

def writePair (a b : Reg) : Fraction :=
  let w := max 1 (max (bitLength a.val) (bitLength b.val)) + 1
  let c := (a.bill.seq b.bill).seq (batch 3 w)
  if b.val = 0 then ⟨0, 1, c⟩ else ⟨a.val, b.val, c⟩

def fact : ℕ → Reg
  | 0 => readNat 1
  | m+1 => op (· * ·) (readNat (m+1)) (fact m)

def binom (h u : ℕ) : Reg :=
  let r := if u ≤ h then op (· / ·) (fact h) (op (· * ·) (fact u) (fact (h-u)))
           else readNat 0
  r.before (batch 4 (max h.size u.size + 1))

/-- Each row gives the next grid point and the CDF numerators at the previous
point (initially zero). All CDFs have denominator q. -/
abbrev Grid := List (ℕ × List ℕ)

def mass (q : ℕ) : ℕ → Reg
  | 0 => readNat 1
  | n+1 => (op (· * ·) (readNat q) (mass q n)).before (batch 1 ((n+1).size + 1))

def cdf : List ℕ → Reg
  | [] => readNat 1
  | a :: l => op (· * ·) (readNat a) (cdf l)

def area (q n x : ℕ) : Grid → Reg
  | [] => readNat 0
  | (y,p) :: g =>
    let width := op (· - ·) (readNat y) (readNat x)
    let tail := op (· - ·) (mass q n) (cdf p)
    op (· + ·) (op (· * ·) width tail) (area q n y g)

def scale (d q n : ℕ) (g : Grid) : Fraction :=
  writePair (area q n 0 g) (op (· * ·) (readNat d) (mass q n))

variable {n : ℕ}
abbrev Key (n : ℕ) := Finset (Fin n)
abbrev Rows (n : ℕ) := List (Key n × ℕ)

def item (D E C : Key n) (e : ℕ) (B : Key n) (v : ℕ) : Reg :=
  let r := if B ∩ D = C then op (· * ·) (binom (n-E.card) (e-B.card)) (readNat v)
           else readNat 0
  r.before (batch (8 * (n+1)^2) (max (max n.size e.size) v.size + 1))

def scan (D E C : Key n) (e : ℕ) : Rows n → Reg
  | [] => readNat 0
  | (B,v) :: t => op (· + ·) (item D E C e B v) (scan D E C e t)

/-- One old cell. Keep the full old fiber size in the denominator. -/
def resetAt (d : ℕ) (m : Fraction) (D E : Key n) (e : ℕ) (C : Key n) (t : Rows n) : Fraction :=
  let pop := binom (n-D.card) (e-C.card)
  let a := op (· * ·) (scan D E C e t) (readNat m.den)
  let b := op (· * ·) (op (· * ·) pop (readNat d)) (readNat m.num)
  writePair a (b.before (batch (4*(n+1)) (max n.size e.size + 1)))

/-- Charge for constructing the scale once. The standalone resetAt reads
the two fields of a supplied scale and incurs only its own local costs. -/
def reset (d q : ℕ) (g : Grid) (D E : Key n) (e : ℕ) (C : Key n) (t : Rows n) : Fraction :=
  let m := scale d q n g
  let f := resetAt d m D E e C t
  { f with bill := m.bill.seq f.bill }

@[simp] theorem read_val (a : ℕ) : (readNat a).val = a := rfl

@[simp] theorem op_val (f : ℕ → ℕ → ℕ) (a b : Reg) :
    (op f a b).val = f a.val b.val := rfl

@[simp] theorem before_val (a : Reg) (b : Bill) : (a.before b).val = a.val := rfl

@[simp] theorem write_real (a b : Reg) :
    (writePair a b).real = (a.val : ℝ) / b.val := by
  by_cases h : b.val = 0 <;> simp [writePair, h, Fraction.real]

theorem write_pos (a b : Reg) : 0 < (writePair a b).den := by
  by_cases h : b.val = 0
  · simp [writePair, h]
  · simpa [writePair, h] using Nat.pos_of_ne_zero h

@[simp] theorem fact_val (k : ℕ) : (fact k).val = k.factorial := by
  induction k <;> simp [fact, Nat.factorial_succ, *]

@[simp] theorem binom_val (h u : ℕ) : (binom h u).val = h.choose u := by
  by_cases hu : u ≤ h
  · simp [binom, hu, Nat.choose_eq_factorial_div_factorial hu]
  · simp [binom, hu, Nat.choose_eq_zero_of_lt (lt_of_not_ge hu)]

@[simp] theorem mass_val (q k : ℕ) : (mass q k).val = q^k := by
  induction k <;> simp [mass, pow_succ', *]

@[simp] theorem cdf_val (l : List ℕ) : (cdf l).val = l.prod := by
  induction l <;> simp [cdf, *]

section Normalization

variable {Ω : Type} [Fintype Ω] {d q x : ℕ} {p : Ω → ℝ} {X : Ω → ℕ} {g : Grid}

/-- The maximum X takes values on the grid, in integer units. Independence
enters exactly through the CDF of X at each left endpoint. -/
def Models (n q : ℕ) (p : Ω → ℝ) (X : Ω → ℕ) (x : ℕ) : Grid → Prop
  | [] => ∀ ω, X ω ≤ x
  | (y, l) :: t =>
    x ≤ y ∧ (∀ ω, x < X ω → y ≤ X ω) ∧ l.length = n ∧ (∀ a ∈ l, a ≤ q) ∧
    (∑ ω, if X ω ≤ x then p ω else 0) = (l.prod : ℝ) / (q : ℝ)^n ∧ Models n q p X y t

private theorem prod_bound (l : List ℕ) (hl : ∀ a ∈ l, a ≤ q) :
    l.prod ≤ q^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hl _ (by simp)) (ih fun b hb => hl b (by simp [hb]))

private theorem area_val (hq : 0 < q) (hp : ∑ ω, p ω = 1)
    (hg : Models n q p X x g) :
    ((area q n x g).val : ℝ) = (∑ ω, p ω * ↑(X ω - x)) * (q : ℝ)^n := by
  induction g generalizing x with
  | nil =>
    have hz (ω) : X ω - x = 0 := Nat.sub_eq_zero_of_le (hg ω)
    simp [area, hz]
  | cons r g ih =>
    obtain ⟨y,l⟩ := r
    obtain ⟨hxy, gap, hl, hc, hm, ht⟩ := hg
    have hprod : l.prod ≤ q^n := hl ▸ prod_bound l hc
    have step (ω) :
        p ω * (↑(X ω - x) : ℝ) =
        (↑(y-x) : ℝ) * (p ω - if X ω ≤ x then p ω else 0) + p ω * ↑(X ω - y) := by
      by_cases h : X ω ≤ x
      · simp [h, Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (h.trans hxy)]
      · have hy := gap ω (lt_of_not_ge h)
        rw [ite_eq_right h, show X ω - x = y - x + (X ω - y) by omega, Nat.cast_add]
        ring
    simp only [area, op_val, read_val, mass_val, cdf_val, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hprod, Nat.cast_pow, ih ht, step, sum_add_distrib, ← mul_sum,
      sum_sub_distrib, hp, hm]
    field_simp

/-- Integrating the product tail computes the expected maximum. No positivity
assumption on the maximum or on the resulting scale is needed. -/
theorem scale_eq (hd : 0 < d) (hq : 0 < q) (hp : ∑ ω, p ω = 1)
    (hg : Models n q p X 0 g) :
    (scale d q n g).real = ∑ ω, p ω * ((X ω : ℝ) / d) := by
  simp only [scale, write_real, op_val, read_val, mass_val, area_val hq hp hg,
    Nat.sub_zero, Nat.cast_mul, Nat.cast_pow, ← mul_div_assoc, ← sum_div]
  field_simp

end Normalization

section Independent

variable {A : Fin n → Type} [∀ i, Fintype (A i)]
variable {P X : ∀ i, A i → ℕ} {q d x : ℕ} {g : Grid}

/-- The grid contains every atom and each stored count is computed from that
law's integer weights. The marks have unit 1/d and the weights unit 1/q. -/
def LawGrid (P X : ∀ i, A i → ℕ) (x : ℕ) : Grid → Prop
  | [] => ∀ i a, X i a ≤ x
  | (y,l) :: t =>
    x ≤ y ∧ (∀ i a, x < X i a → y ≤ X i a) ∧
    l = List.ofFn (fun i => ∑ a, if X i a ≤ x then P i a else 0) ∧ LawGrid P X y t

private theorem product_cdf (P X : ∀ i, A i → ℕ) (q x : ℕ) :
    (∑ ω : ∀ i, A i, if univ.sup (fun i => X i (ω i)) ≤ x
      then ∏ i, ((P i (ω i) : ℝ) / q) else 0) =
    ((List.ofFn (fun i => ∑ a, if X i a ≤ x then P i a else 0)).prod : ℝ) / (q : ℝ)^n := by
  calc
    _ = ∑ ω : ∀ i, A i, ∏ i, if X i (ω i) ≤ x then (P i (ω i) : ℝ) / q else 0 := by
          apply sum_congr rfl
          intro ω _
          simp [Finset.sup_le_iff, Fintype.prod_ite_zero]
    _ = ∏ i, ∑ a, if X i a ≤ x then (P i a : ℝ) / q else 0 :=
          (Fintype.prod_sum (fun i a => if X i a ≤ x then (P i a : ℝ) / q else 0)).symm
    _ = _ := by
          have h (b : Prop) [Decidable b] (a : ℝ) :
              (if b then a / q else 0) = (if b then a else 0) / (q : ℝ) := by split <;> simp
          simp only [h, ← sum_div, prod_div_distrib, prod_const, card_univ,
            Fintype.card_fin, Fin.prod_ofFn, Nat.cast_prod, Nat.cast_sum, Nat.cast_ite,
            Nat.cast_zero]

private theorem LawGrid.models (hp : ∀ i, ∑ a, P i a = q) (hg : LawGrid P X x g) :
    Models n q (fun ω : ∀ i, A i => ∏ i, ((P i (ω i) : ℝ) / q))
      (fun ω => univ.sup fun i => X i (ω i)) x g := by
  induction g generalizing x with
  | nil => exact fun ω => Finset.sup_le fun i _ => hg i (ω i)
  | cons row g ih =>
    obtain ⟨y,l⟩ := row
    obtain ⟨hxy, gap, rfl, ht⟩ := hg
    refine ⟨hxy, ?_, List.length_ofFn, ?_, product_cdf P X q x, ih ht⟩
    · intro ω h
      by_contra! hy
      apply (not_le.mpr h)
      apply Finset.sup_le
      intro i hi
      by_contra! hxi
      exact (not_le.mpr hy) ((gap i _ hxi).trans (le_sup (f := fun j => X j (ω j)) hi))
    · intro v hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact (sum_le_sum fun a _ => show (if X i a ≤ x then P i a else 0) ≤ P i a by
        split <;> simp).trans_eq (hp i)

/-- Exact expectation of the maximum under the product of the individual
finite laws. The product outcome space occurs only in the specification. -/
theorem scale_eq_max (hd : 0 < d) (hq : 0 < q) (hp : ∀ i, ∑ a, P i a = q)
    (hg : LawGrid P X 0 g) :
    (scale d q n g).real =
      ∑ ω : ∀ i, A i, (∏ i, ((P i (ω i) : ℝ) / q)) *
        ((univ.sup (fun i => X i (ω i)) : ℕ) : ℝ) / d := by
  have hs : (∑ ω : ∀ i, A i, ∏ i, ((P i (ω i) : ℝ) / q)) = 1 := by
    rw [← Fintype.prod_sum (fun i a => (P i a : ℝ) / q)]
    simp [← sum_div, ← Nat.cast_sum, hp, hq.ne']
  rw [scale_eq hd hq hs (hg.models hp)]
  simp [mul_div_assoc]

end Independent

section Fibers

def label (D : Key n) (i : Fin n) := if i ∈ D then some i else none

private theorem seen (D R : Key n) (i : Fin n) :
    Sparse.counts (label D) R (some i) = if i ∈ R ∩ D then 1 else 0 := by
  have he : R.filter (fun j => label D j = some i) =
      if i ∈ R ∩ D then {i} else ∅ := by
    ext j
    by_cases h : j = i
    · subst j
      by_cases hi : i ∈ D <;> by_cases hr : i ∈ R <;> simp [label, hi, hr]
    · split <;> by_cases hj : j ∈ D <;> simp [label, h, hj]
  rw [Sparse.counts, he]
  split <;> simp

private theorem unseen (D R : Key n) :
    Sparse.counts (label D) R none = (R \ D).card := by
  unfold Sparse.counts
  congr 1
  ext i
  by_cases h : i ∈ D <;> simp [label, h]

theorem fiber_iff {D S R : Key n} :
    R ∈ Group.fiber (label D) S ↔ R.card = S.card ∧ R ∩ D = S ∩ D := by
  rw [Group.mem_fiber]
  constructor
  · intro h
    refine ⟨Group.card_eq h, ?_⟩
    ext i
    have hi := congrFun h (some i)
    rw [seen, seen] at hi
    by_cases hr : i ∈ R ∩ D <;> by_cases hs : i ∈ S ∩ D <;>
      simp only [hr, hs, ↓reduceIte, one_ne_zero, zero_ne_one] at hi ⊢
  · rintro ⟨hc, he⟩
    funext b
    cases b with
    | some i => rw [seen, seen, he]
    | none =>
      rw [unseen, unseen]
      have h := card_sdiff_add_card_inter R D
      rw [hc, he] at h
      exact Nat.add_right_cancel (h.trans (card_sdiff_add_card_inter S D).symm)

def cell (E : Key n) (e : ℕ) (B : Key n) :=
  (slice (Fin n) e).filter (fun R => R ∩ E = B)

@[simp] theorem mem_cell {E R B : Key n} {e : ℕ} :
    R ∈ cell E e B ↔ R.card = e ∧ R ∩ E = B := by simp [cell]

theorem cell_card {E B : Key n} {e : ℕ} (hb : B ⊆ E) (he : B.card ≤ e) :
    (cell E e B).card = (n - E.card).choose (e - B.card) := by
  let H := univ \ E
  have hc : H.card = n - E.card := by simp [H, card_sdiff_of_subset]
  rw [← hc, ← card_powersetCard]
  refine card_bij' (fun R _ => R \ E) (fun L _ => B ∪ L) ?_ ?_ ?_ ?_
  · intro R hR
    obtain ⟨hr, hi⟩ := mem_cell.mp hR
    have h := card_sdiff_add_card_inter R E
    rw [hi, hr] at h
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _), by omega⟩
  · intro L hL
    obtain ⟨hl, hcard⟩ := mem_powersetCard.mp hL
    have hd : Disjoint B L :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hl hj)).2 (hb hi)
    refine mem_cell.mpr ⟨by rw [card_union_of_disjoint hd, hcard, Nat.add_sub_of_le he], ?_⟩
    ext i
    simp only [mem_inter, mem_union]
    have ha : i ∈ L → i ∉ E := fun h => (mem_sdiff.mp (hl h)).2
    exact ⟨fun ⟨h,h'⟩ => h.resolve_right (fun h'' => ha h'' h'), fun h => ⟨.inl h,hb h⟩⟩
  · intro R hR
    rw [← (mem_cell.mp hR).2]
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · intro L hL
    have hl := (mem_powersetCard.mp hL).1
    ext i
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨h,h'⟩ => h.resolve_left (fun h'' => h' (hb h'')),
      fun h => ⟨.inr h,(mem_sdiff.mp (hl h)).2⟩⟩

theorem fiber_card (D S : Key n) :
    (Group.fiber (label D) S).card = (n-D.card).choose (S.card-(S ∩ D).card) := by
  have hf : Group.fiber (label D) S = cell D S.card (S ∩ D) := by
    ext R
    rw [fiber_iff, mem_cell]
  rw [hf, cell_card inter_subset_right (card_le_card inter_subset_left)]

end Fibers

/-- Feasible child keys at a given rank, before imposing the cap. -/
def Feasible (E : Key n) (e : ℕ) (B : Key n) :=
  B ⊆ E ∧ B.card ≤ e ∧ e - B.card ≤ n - E.card

theorem feasible_inter (E S : Key n) : Feasible E S.card (S ∩ E) := by
  refine ⟨inter_subset_right, card_le_card inter_subset_left, ?_⟩
  have hs := card_sdiff_add_card_inter S E
  have h := card_le_card (sdiff_subset_sdiff (subset_univ S) (Subset.refl E))
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h
  omega

/-- The input contains all and only represented keys, with a single
numerator per key. Values are in the original units. -/
structure Represents (d : ℕ) (E : Key n) (e K : ℕ) (t : Rows n) (U : Key n → ℝ) : Prop where
  unique : (t.map Prod.fst).Nodup
  sound : ∀ B v, (B,v) ∈ t → Feasible E e B ∧ B.card ≤ K ∧ (v : ℝ) / d = U B
  complete : ∀ B, Feasible E e B → B.card ≤ K → B ∈ t.map Prod.fst

variable {D E S B : Key n} {e K d q v : ℕ} {t : Rows n} {U : Key n → ℝ}

private theorem nested_count (hDE : D ⊆ E) (hb : Feasible E S.card B) :
    ((Group.fiber (label D) S).filter (fun R => R ∩ E = B)).card =
      if B ∩ D = S ∩ D then (n-E.card).choose (S.card-B.card) else 0 := by
  have hi (R : Key n) (h : R ∩ E = B) : R ∩ D = B ∩ D := by
    rw [← h, inter_assoc, inter_eq_right.mpr hDE]
  split
  next h =>
    have he : (Group.fiber (label D) S).filter (fun R => R ∩ E = B) = cell E S.card B := by
      ext R
      rw [mem_filter, fiber_iff, mem_cell]
      exact ⟨fun a => ⟨a.1.1,a.2⟩, fun a => ⟨⟨a.1,(hi R a.2).trans h⟩,a.2⟩⟩
    rw [he, cell_card hb.1 hb.2.1]
  next h =>
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro R hR
    obtain ⟨hr, he⟩ := mem_filter.mp hR
    exact h ((hi R he).symm.trans (fiber_iff.mp hr).2)

/-- A specification for the contribution of one key in the input. -/
private def credit (A : Key n) : Rows n → ℕ
  | [] => 0
  | (B,v) :: l => (if A = B then v else 0) + credit A l

private theorem credit_zero (h : B ∉ t.map Prod.fst) : credit B t = 0 := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨A,v⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [credit, h.1, ih h.2]

private theorem credit_mem (hu : (t.map Prod.fst).Nodup) (hv : (B,v) ∈ t) :
    credit B t = v := by
  induction t with
  | nil => simp at hv
  | cons x t ih =>
    obtain ⟨A,w⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hu
    rcases List.mem_cons.mp hv with he | ht
    · cases he
      simp [credit, credit_zero hu.1]
    · have h : B ≠ A := by
        rintro rfl
        exact hu.1 (List.mem_map.mpr ⟨(B,v), ht, rfl⟩)
      simp [credit, h, ih hu.2 ht]

private theorem scan_sum (hDE : D ⊆ E)
    (h : ∀ B v, (B,v) ∈ t → Feasible E S.card B) :
    (scan D E (S ∩ D) S.card t).val =
      ∑ R ∈ Group.fiber (label D) S, credit (R ∩ E) t := by
  induction t with
  | nil => simp [scan, credit]
  | cons x t ih =>
    obtain ⟨B,v⟩ := x
    have ht := ih fun A w ha => h A w (List.mem_cons_of_mem _ ha)
    have hb := h B v (by simp)
    simp only [scan, op_val, ht, credit, sum_add_distrib, ← sum_filter, sum_const,
      smul_eq_mul, nested_count hDE hb]
    by_cases he : B ∩ D = S ∩ D <;> simp [item, he]

private theorem credit_value (ht : Represents d E e K t U) (hb : Feasible E e B) :
    (credit B t : ℝ) / d = if B.card ≤ K then U B else 0 := by
  split
  next h =>
    obtain ⟨⟨A,v⟩, ha, rfl⟩ := List.mem_map.mp (ht.complete B hb h)
    rw [credit_mem ht.unique ha]
    exact (ht.sound A v ha).2.2
  next h =>
    have hz : B ∉ t.map Prod.fst := by
      intro hm
      obtain ⟨⟨A,v⟩, ha, rfl⟩ := List.mem_map.mp hm
      exact h (ht.sound A v ha).2.1
    simp [credit_zero hz]

theorem reset_den_pos (d q : ℕ) (g : Grid) (D E : Key n) (e : ℕ) (C : Key n) (t : Rows n) :
    0 < (reset d q g D E e C t).den := write_pos _ _

/-- The executable returns the old conditional expectation of the normalized,
truncated next table. At scale zero the result is zero, as is real division by zero. -/
theorem resetAt_eq_project (m : Fraction) (hDE : D ⊆ E)
    (ht : Represents d E S.card K t U) :
    (resetAt d m D E S.card (S ∩ D) t).real =
      Group.project (label D)
        (fun R => if (R ∩ E).card ≤ K then U (R ∩ E) / m.real else 0) S := by
  have hv (R : Key n) (hR : R ∈ Group.fiber (label D) S) :
      (if (R ∩ E).card ≤ K then U (R ∩ E) / m.real else 0) =
        (credit (R ∩ E) t : ℝ) / d / m.real := by
    have hr := feasible_inter E R
    rw [(fiber_iff.mp hR).1] at hr
    rw [credit_value ht hr]
    split <;> simp
  have hs := scan_sum hDE (S := S) (t := t) fun B v h => (ht.sound B v h).1
  rw [Group.project, expect_eq_sum_div_card, sum_congr rfl hv, ← sum_div, ← sum_div,
    ← Nat.cast_sum, ← hs, fiber_card]
  simp only [resetAt, write_real, before_val, op_val, read_val, binom_val, Nat.cast_mul]
  simp only [Fraction.real, div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem reset_eq_project (q : ℕ) (g : Grid) (hDE : D ⊆ E)
    (ht : Represents d E S.card K t U) :
    (reset d q g D E S.card (S ∩ D) t).real =
      Group.project (label D)
        (fun R => if (R ∩ E).card ≤ K then U (R ∩ E) / (scale d q n g).real else 0) S :=
  resetAt_eq_project (scale d q n g) hDE ht

theorem reset_eq_expected {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {X : Ω → ℕ} {g : Grid}
    (hd : 0 < d) (hq : 0 < q) (hp : ∑ ω, p ω = 1) (hg : Models n q p X 0 g)
    (hDE : D ⊆ E) (ht : Represents d E S.card K t U) :
    (reset d q g D E S.card (S ∩ D) t).real =
      Group.project (label D)
        (fun R => if (R ∩ E).card ≤ K then U (R ∩ E) / (∑ ω, p ω * ((X ω : ℝ) / d))
          else 0) S := by
  rw [reset_eq_project q g hDE ht, scale_eq hd hq hp hg]

theorem reset_zero {g : Grid} (hDE : D ⊆ E) (ht : Represents d E S.card K t U)
    (hz : (scale d q n g).real = 0) :
    (reset d q g D E S.card (S ∩ D) t).real = 0 := by
  rw [reset_eq_project q g hDE ht, hz]
  simp [Group.project]

private def decode (E : Key n) (a : Fin K → Option E) : Key n :=
  E.filter fun i => ∃ j, (a j).map Subtype.val = some i

private theorem padded (hb : B ⊆ E) (hk : B.card ≤ K) :
    ∃ a : Fin K → Option E, decode E a = B := by
  let f : B ↪ Fin K := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa using hk))
  let code : B → Option E := fun i => some ⟨i.val, hb i.property⟩
  let a := Function.extend f code (fun _ => none)
  refine ⟨a, ?_⟩
  ext i
  rw [decode, mem_filter]
  constructor
  · rintro ⟨_, j, hj⟩
    by_cases h : ∃ b, f b = j
    · obtain ⟨b, rfl⟩ := h
      simp only [a, f.injective.extend_apply, code, Option.map_some, Option.some.injEq] at hj
      exact hj ▸ b.property
    · simp [a, Function.extend_apply' _ _ _ h] at hj
  · intro hi
    refine ⟨hb hi, f ⟨i,hi⟩, ?_⟩
    simp [a, f.injective.extend_apply, code]

theorem Represents.length_le (ht : Represents d E e K t U) :
    t.length ≤ (E.card + 1)^K := by
  let keys := (t.map Prod.fst).toFinset
  have hk : keys.card = t.length := by simp [keys, List.toFinset_card_of_nodup ht.unique]
  have he : keys ⊆ univ.image (decode E (K := K)) := by
    intro B hB
    obtain ⟨⟨A,v⟩, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    obtain ⟨hf, hh, _⟩ := ht.sound A v ha
    obtain ⟨a, h⟩ := padded hf.1 hh
    exact mem_image.mpr ⟨a, mem_univ _, h⟩
  rw [← hk]
  simpa [Fintype.card_fun] using (card_le_card he).trans card_image_le

section Cost

/-- A register uses at most w magnitude bits, plus one framing bit. -/
structure Reg.Fits (a : Reg) (steps w : ℕ) : Prop where
  visits : a.bill.visits ≤ steps
  peak : a.bill.peak ≤ w + 1
  size : a.val.size ≤ w

structure Fraction.Fits (a : Fraction) (steps w : ℕ) : Prop where
  visits : a.bill.visits ≤ steps
  peak : a.bill.peak ≤ w + 1
  num : a.num.size ≤ w
  den : a.den.size ≤ w

variable {a b : Reg} {i j r s w z : ℕ}

private theorem size_self (k : ℕ) : k.size ≤ k :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem Measured.read_fits {k : ℕ} (h : k.size ≤ w) : (readNat k).Fits 1 w :=
  ⟨le_rfl, Nat.succ_le_succ h, h⟩

open Measured

theorem Reg.Fits.mono (ha : a.Fits i w) (hi : i ≤ j) (hw : w ≤ z) :
    a.Fits j z :=
  ⟨ha.visits.trans hi, ha.peak.trans (Nat.succ_le_succ hw), ha.size.trans hw⟩

theorem Reg.Fits.seq {c : Bill} (ha : a.Fits i w)
    (hv : c.visits ≤ j) (hw : c.peak ≤ w + 1) :
    (a.before c).Fits (j+i) w :=
  ⟨Nat.add_le_add hv ha.visits, max_le hw ha.peak, ha.size⟩

theorem Reg.Fits.bin {f : ℕ → ℕ → ℕ} (ha : a.Fits i w) (hb : b.Fits j z)
    (hw : w ≤ s) (hz : z ≤ s) (hf : (f a.val b.val).size ≤ s) :
    (op f a b).Fits (i+j+1) s :=
  ⟨Nat.succ_le_succ (Nat.add_le_add ha.visits hb.visits),
   max_le (max_le (ha.peak.trans (Nat.succ_le_succ hw)) (hb.peak.trans (Nat.succ_le_succ hz)))
    (Nat.succ_le_succ (max_le (max_le (ha.size.trans hw) (hb.size.trans hz)) hf)), hf⟩

theorem Reg.Fits.mul (ha : a.Fits i w) (hb : b.Fits j z) :
    (op (· * ·) a b).Fits (i+j+1) (w+z) := by
  apply ha.bin hb (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp ha.size) (Nat.size_le.mp hb.size)

theorem Reg.Fits.sub (ha : a.Fits i w) (hb : b.Fits j z) (hz : z ≤ w) :
    (op (· - ·) a b).Fits (i+j+1) w :=
  ha.bin hb le_rfl hz ((Nat.size_le_size (Nat.sub_le _ _)).trans ha.size)

theorem Reg.Fits.add (ha : a.Fits i w) (hb : b.Fits j z) (hw : w ≤ z) :
    (op (· + ·) a b).Fits (i+j+1) (z+1) := by
  apply ha.bin hb (by omega) (by omega)
  apply Nat.size_le.mpr
  rw [pow_succ, mul_two]
  exact Nat.add_lt_add (Nat.size_le.mp (ha.size.trans hw)) (Nat.size_le.mp hb.size)

theorem Measured.write_fits (ha : a.Fits i w) (hb : b.Fits j w) (hw : 1 ≤ w) :
    (writePair a b).Fits (i+j+3) w := by
  have hv := Nat.add_le_add_right (Nat.add_le_add ha.visits hb.visits) 3
  have hp := max_le (max_le ha.peak hb.peak)
    (Nat.succ_le_succ (max_le hw (max_le ha.size hb.size)))
  unfold writePair
  split
  · exact ⟨hv,hp,Nat.zero_le _,by change Nat.size 1 ≤ w; rwa [Nat.size_one]⟩
  · exact ⟨hv,hp,ha.size,hb.size⟩

alias Measured.mono := Reg.Fits.mono
alias Measured.seq := Reg.Fits.seq
alias Measured.bin := Reg.Fits.bin
alias Measured.mul := Reg.Fits.mul
alias Measured.sub := Reg.Fits.sub
alias Measured.add := Reg.Fits.add

private theorem fact_fits {k : ℕ} (hk : k ≤ n) :
    (fact k).Fits (2*k+1) (1+k*n) := by
  induction k with
  | zero => simpa [fact] using read_fits (le_refl (1 : ℕ).size)
  | succ k ih =>
    rw [fact]
    have h := (read_fits ((size_self _).trans hk)).mul (ih (by omega))
    exact h.mono (by omega) (by rw [Nat.succ_mul]; omega)

private theorem binom_fits {h u : ℕ} (hh : h ≤ n) (hu : u ≤ n) :
    (binom h u).Fits (4*n+9) (2+n*n) := by
  have hw := (size_self h).trans hh
  have hz := (size_self u).trans hu
  have hn : n ≤ n*n := Nat.le_self_pow (by decide) _ |>.trans_eq (pow_two _)
  unfold binom
  split
  next he =>
    have ha := fact_fits hh
    have hb := (fact_fits hu).mul (fact_fits ((Nat.sub_le h u).trans hh))
    have h1 : h*n ≤ n*n := Nat.mul_le_mul_right n hh
    have h2 : u*n + (h-u)*n = h*n := by rw [← add_mul, Nat.add_sub_of_le he]
    have hr := ha.bin (f := (· / ·)) hb (s := 2+n*n) (by omega) (by omega)
      ((Nat.size_le_size (Nat.div_le_self _ _)).trans (ha.size.trans (by omega)))
    exact (hr.seq (c := batch 4 (max h.size u.size + 1)) (j := 4) le_rfl
      (by simp only [batch]; omega)).mono (by omega) le_rfl
  next =>
    have hr := read_fits (show Nat.size 0 ≤ 2+n*n from Nat.zero_le _)
    exact (hr.seq (c := batch 4 (max h.size u.size + 1)) (j := 4) le_rfl
      (by simp only [batch]; omega)).mono (by omega) le_rfl

private theorem mass_fits (n : ℕ) (hw : 1 ≤ w) (hq : q.size ≤ w) :
    (mass q n).Fits (3*n+1) (1+n*w) := by
  induction n with
  | zero => simpa [mass] using read_fits (le_refl (1 : ℕ).size)
  | succ k ih =>
    rw [mass]
    have hk : k ≤ k*w := Nat.le_mul_of_pos_right _ hw
    have hs := size_self (k+1)
    have h := (read_fits hq).mul ih
    exact (h.seq (c := batch 1 ((k+1).size+1)) (j := 1) le_rfl
      (by simp only [batch]; omega)).mono (by omega) (by rw [Nat.succ_mul]; omega)

private theorem cdf_fits {l : List ℕ} (hl : ∀ a ∈ l, a.size ≤ w) :
    (cdf l).Fits (2*l.length+1) (1+l.length*w) := by
  induction l with
  | nil => simpa [cdf] using read_fits (le_refl (1 : ℕ).size)
  | cons a l ih =>
    rw [cdf, List.length_cons]
    have h := (read_fits (hl a (by simp))).mul (ih fun b hb => hl b (by simp [hb]))
    exact h.mono (by omega) (by rw [Nat.succ_mul]; omega)

/-- The grid is rectangular. All input magnitude fields fit w bits. -/
def GridFits (n w : ℕ) (g : Grid) :=
  ∀ y l, (y,l) ∈ g → y.size ≤ w ∧ l.length = n ∧ ∀ a ∈ l, a.size ≤ w

variable {g : Grid} {x : ℕ} {C : Key n}

private theorem area_fits (hg : GridFits n w g) (hw : 1 ≤ w) (hq : q.size ≤ w)
    (hx : x.size ≤ w) :
    (area q n x g).Fits (1+g.length*(5*n+8)) (w+(1+n*w)+g.length) := by
  induction g generalizing x with
  | nil =>
    simp only [area, List.length_nil, zero_mul, add_zero]
    exact read_fits (Nat.zero_le _)
  | cons row g ih =>
    obtain ⟨y,l⟩ := row
    obtain ⟨hy,hl,ha⟩ := hg y l (by simp)
    have ht := ih (fun a b h => hg a b (List.mem_cons_of_mem _ h)) hy
    have hc := cdf_fits ha
    rw [hl] at hc
    have h1 := (read_fits hy).sub (read_fits hx) le_rfl
    have h2 := (mass_fits n hw hq).sub hc le_rfl
    have h := (h1.mul h2).add ht (Nat.le_add_right _ _)
    rw [area, List.length_cons, Nat.succ_mul]
    exact h.mono (by omega) (by omega)

theorem scale_cost (hg : GridFits n w g) (hw : 1 ≤ w) (hq : q.size ≤ w) (hd : d.size ≤ w) :
    (scale d q n g).Fits (g.length*(5*n+8)+3*n+7) (w+(1+n*w)+g.length) := by
  have ha := area_fits hg hw hq (x := 0) (Nat.zero_le _)
  have hb := (read_fits hd).mul (mass_fits n hw hq)
  have h := write_fits ha (hb.mono le_rfl (Nat.le_add_right _ _)) (by omega)
  rw [scale, show g.length*(5*n+8)+3*n+7 =
    (1+g.length*(5*n+8))+(1+(3*n+1)+1)+3 by omega]
  exact h

private theorem item_fits (D E C B : Key n) (he : e ≤ n) (hv : v.size ≤ w) :
    (item D E C e B v).Fits (8*(n+1)^2+(4*n+11)) (2+n*n+w) := by
  have hn : n ≤ n*n := Nat.le_self_pow (by decide) _ |>.trans_eq (pow_two _)
  have hn' := size_self n
  have he' := size_self e
  have hp : max (max n.size e.size) v.size + 1 ≤ 2+n*n+w+1 := by omega
  unfold item
  split
  next =>
    have hb := binom_fits (Nat.sub_le n E.card) ((Nat.sub_le e B.card).trans he)
    exact ((hb.mul (read_fits hv)).mono (show 4*n+9+1+1 ≤ 4*n+11 by omega) le_rfl).seq
      le_rfl hp
  next =>
    exact ((read_fits (show Nat.size 0 ≤ 2+n*n+w from Nat.zero_le _)).mono
      (show 1 ≤ 4*n+11 by omega) le_rfl).seq le_rfl hp

/-- The lookup key is read from the same row as its numerator. -/
def RowsFit (w : ℕ) (t : Rows n) := ∀ B v, (B,v) ∈ t → v.size ≤ w

private theorem scan_value_le (D E C : Key n) (he : e ≤ n) (ht : RowsFit w t) :
    (scan D E C e t).val ≤ t.length * 2^(2+n*n+w) := by
  induction t with
  | nil => simp [scan]
  | cons row t ih =>
    obtain ⟨B,v⟩ := row
    have h := item_fits D E C B he (ht B v (by simp))
    have h' := ih fun A a ha => ht A a (List.mem_cons_of_mem _ ha)
    rw [scan, op_val, List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add h' (Nat.size_le.mp h.size).le

private theorem scan_size (D E C : Key n) (he : e ≤ n) (ht : RowsFit w t)
    (hu : (t.map Prod.fst).Nodup) :
    (scan D E C e t).val.size ≤ 2+n*n+w+n+1 := by
  have hlen : t.length ≤ 2^n := by
    have h := (t.map Prod.fst).toFinset.card_le_univ
    simpa [List.toFinset_card_of_nodup hu, Key] using h
  apply Nat.size_le.mpr
  refine (scan_value_le D E C he ht).trans_lt ?_
  rw [add_assoc _ n 1, pow_add 2 _ (n+1), mul_comm]
  have hn : 2^n < 2^(n+1) := by
    rw [pow_succ]
    have : 0 < 2^n := by positivity
    omega
  exact Nat.mul_lt_mul_of_pos_left (hlen.trans_lt hn) (by positivity)

private theorem scan_fits (D E C : Key n) (he : e ≤ n) (ht : RowsFit w t)
    (hu : (t.map Prod.fst).Nodup) :
    (scan D E C e t).Fits (1+t.length*(8*(n+1)^2+4*n+12)) (2+n*n+w+n+1) := by
  induction t with
  | nil =>
    simp only [scan, List.length_nil, zero_mul, add_zero]
    exact read_fits (Nat.zero_le _)
  | cons row t ih =>
    obtain ⟨B,v⟩ := row
    have hv := item_fits D E C B he (ht B v (by simp))
    have h := ih (fun A a ha => ht A a (List.mem_cons_of_mem _ ha))
      (List.nodup_cons.mp hu).2
    have hs := scan_size D E C he ht hu
    rw [scan, op_val] at hs
    rw [scan, List.length_cons, Nat.succ_mul]
    exact (hv.bin (f := (· + ·)) h (by omega) le_rfl hs).mono (by omega) le_rfl

/-- Grid length m, table length r, population n. -/
def visitBound (n m r : ℕ) := m*(5*n+8)+3*n+7 + (1+r*(8*(n+1)^2+4*n+12)) + 8*n+22

/-- Maximum magnitude bits, independent of the number of child rows. -/
def widthBound (n m w : ℕ) := (2+n*n+w+n+1) + (w+(1+n*w)+m)

theorem resetAt_cost (D E C : Key n) {m : Fraction} (he : e ≤ n) (hd : d.size ≤ w)
    (hnum : m.num.size ≤ z) (hden : m.den.size ≤ z)
    (ht : RowsFit w t) (hu : (t.map Prod.fst).Nodup) :
    (resetAt d m D E e C t).Fits (1+t.length*(8*(n+1)^2+4*n+12)+8*n+22)
      (2+n*n+w+n+1+z) := by
  have hs := scan_fits D E C he ht hu
  have ha := hs.mul (read_fits hden)
  have hb := binom_fits (Nat.sub_le n D.card) ((Nat.sub_le e C.card).trans he)
  have hc := (hb.mul (read_fits hd)).mul (read_fits hnum)
  have hn := size_self n
  have he' := size_self e
  have h2 := (hc.mono le_rfl (show _ ≤ 2+n*n+w+n+1+z by omega)).seq
    (c := batch (4*(n+1)) (max n.size e.size+1)) (j := 4*(n+1))
    le_rfl (by simp only [batch]; omega)
  have h := write_fits ha h2 (by omega)
  unfold resetAt
  convert h using 1
  ring

private theorem reset_fits (D E C : Key n) (he : e ≤ n) (hw : 1 ≤ w)
    (hd : d.size ≤ w) (hq : q.size ≤ w) (hg : GridFits n w g)
    (ht : RowsFit w t) (hu : (t.map Prod.fst).Nodup) :
    (reset d q g D E e C t).Fits (visitBound n g.length t.length) (widthBound n g.length w) := by
  have hm := scale_cost hg hw hq hd
  have hf := resetAt_cost D E C he hd hm.num hm.den ht hu
  have hv := Nat.add_le_add hm.visits hf.visits
  exact ⟨hv.trans (by unfold visitBound; omega),
    max_le (hm.peak.trans (by unfold widthBound; omega)) hf.peak, hf.num, hf.den⟩

/-- Every visit is charged locally. The last inequality replaces both measured
quantities by explicit polynomials. The peak includes both output fields. -/
theorem reset_cost (D E C : Key n) (he : e ≤ n) (hw : 1 ≤ w)
    (hd : d.size ≤ w) (hq : q.size ≤ w) (hg : GridFits n w g)
    (ht : RowsFit w t) (hu : (t.map Prod.fst).Nodup) :
    let f := reset d q g D E e C t
    let v := visitBound n g.length t.length
    let b := widthBound n g.length w
    f.Fits v b ∧ f.bill.charge ≤ f.bill.visits * f.bill.peak^2 ∧
      f.bill.charge ≤ v * (b+1)^2 := by
  have h := reset_fits D E C he hw hd hq hg ht hu
  exact ⟨h, Bill.priced _, (Bill.priced _).trans
    (Nat.mul_le_mul h.visits (Nat.pow_le_pow_left h.peak _))⟩

theorem sparse_cost (D C : Key n) (he : e ≤ n) (hw : 1 ≤ w)
    (hd : d.size ≤ w) (hq : q.size ≤ w) (hg : GridFits n w g)
    (ht : RowsFit w t) (hr : Represents d E e K t U) :
    (reset d q g D E e C t).bill.charge ≤
      visitBound n g.length ((E.card+1)^K) * (widthBound n g.length w + 1)^2 := by
  apply (reset_cost D E C he hw hd hq hg ht hr.unique).2.2.trans
  unfold visitBound
  gcongr
  exact hr.length_le

end Cost

section Regression

/- Six labels with rank three, old key {0} and cap two on {0,1,2}.
There are ten completions. Each of {0}, {0,1} and {0,2} has weight three.
The tenth completion overflows. The maximum is 1 or 2 with equal probability.
Renormalizing by the represented mass would incorrectly return 3. -/
private def sample (grid : Grid) :=
  reset 2 2 grid {0} {0,1,2} 3 {0} (n := 6)
    [(∅,7),({0},6),({1},400),({2},500),({0,1},9),({0,2},12),({1,2},800)]

example :
    let r := sample [(2,[0,1,2,2,2,2]),(4,[2,1,2,2,2,2])]
    r.num * 10 = 27 * r.den ∧ r.den ≠ 0 := by
  decide +kernel

example : (sample []).num = 0 ∧ (sample []).den = 1 := by
  decide +kernel

end Regression

end ProphetSeparation.EPTAS
