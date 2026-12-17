module

public import ProphetSeparation.EPTAS.Reset
import Mathlib.Tactic.Positivity

/-!
# Listed rational inputs

Each natural is written as a unary length terminated by a zero, then that many
binary digits. Lists use a one before each element and a final zero. Products
are concatenated. Thus zero, empty lists and unreduced fractions have specified
lengths too. The initial pass reads the entire string one bit at a time.

`ListedInput.I` gives the independent laws, aggregating tied marks without
discarding zero-mass atoms. `ListedInput.mean` recovers expectation by a plain
scan of the supplied row, even when distinct pairs denote the same rational.
-/

@[expose] public section
namespace ProphetSeparation.EPTAS
open Finset

/-- Framed length of a binary integer. -/
def wordBits (a : ℕ) := 2 * a.size + 1

/-- Terminated list, with a tag for every cons. -/
def listBits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 1
  | a :: l => 1 + f a + listBits f l

/-- Raw unsigned fraction. Positivity of the denominator is a validity condition. -/
structure RatPair where
  num : ℕ
  den : ℕ
  deriving Repr, DecidableEq

/-- Mathematical value of a raw fraction. -/
noncomputable def RatPair.real (a : RatPair) : ℝ := (a.num : ℝ) / a.den

/-- Two self-delimiting integers. -/
def RatPair.bits (a : RatPair) := wordBits a.num + wordBits a.den

/-- One listed outcome with its probability. -/
structure Atom where
  mark : RatPair
  prob : RatPair
  deriving Repr, DecidableEq

/-- Encoding size of one outcome. -/
def Atom.bits (a : Atom) := a.mark.bits + a.prob.bits

/-- Accuracy followed by one explicit row for each label, in label order. -/
structure ListedInput where
  acc : RatPair
  rows : List (List Atom)
  deriving Repr

namespace ListedInput
variable (x : ListedInput)

/-- Number of labels. -/
def n := x.rows.length

/-- The row at a label. An implementation by traversal pays for the preceding rows. -/
def row (i : Fin x.n) := x.rows.get i

/-- Relative error requested. -/
noncomputable def eps := x.acc.real

/-- Integer parameter, the ceiling of the reciprocal accuracy on valid inputs. -/
def k := (x.acc.den + x.acc.num - 1) / x.acc.num

/-- Input length, including the entire accuracy specification. -/
def bits := x.acc.bits + listBits (listBits Atom.bits) x.rows

/-- Initial read of every framed bit, including all four integers in each atom. -/
def read : Bill := batch x.bits 1

/-- Probability rows need only sum to one. Ties, zero marks, zero probabilities
and the empty collection of labels are allowed. -/
structure Valid : Prop where
  acc_pos : 0 < x.acc.num
  acc_lt : x.acc.num < x.acc.den
  den : ∀ i a, a ∈ x.row i → 0 < a.mark.den ∧ 0 < a.prob.den
  total : ∀ i, ((x.row i).map fun a => a.prob.real).sum = 1

end ListedInput

variable {α : Type} (f : α → ℕ) (l : List α)

theorem length_le_listBits : l.length ≤ listBits f l := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, listBits]; omega

theorem le_listBits_of_mem {a : α} (ha : a ∈ l) : f a ≤ listBits f l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [listBits]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem listBits_le {w : ℕ} (h : ∀ a ∈ l, f a ≤ w) :
    listBits f l ≤ l.length * (1+w) + 1 := by
  induction l with
  | nil => simp [listBits]
  | cons a l ih =>
    have := h a List.mem_cons_self
    specialize ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [listBits, List.length_cons, Nat.succ_mul]
    omega

namespace ListedInput
variable (x : ListedInput)

@[simp] theorem read_charge : x.read.charge = x.bits := by simp [read, batch]

theorem n_le_bits : x.n ≤ x.bits :=
  (length_le_listBits _ _).trans (Nat.le_add_left _ _)

theorem acc_bits_le : x.acc.bits ≤ x.bits := Nat.le_add_right _ _

theorem row_bits_le (i : Fin x.n) : listBits Atom.bits (x.row i) ≤ x.bits :=
  (le_listBits_of_mem _ _ (List.get_mem x.rows i)).trans (Nat.le_add_left _ _)

theorem row_length_le_bits (i : Fin x.n) : (x.row i).length ≤ x.bits :=
  (length_le_listBits _ _).trans (x.row_bits_le i)

theorem atom_bits_le (i : Fin x.n) (a : Atom) (ha : a ∈ x.row i) : a.bits ≤ x.bits :=
  (le_listBits_of_mem Atom.bits _ ha).trans (x.row_bits_le i)

noncomputable section

theorem eps_pos (h : x.Valid) : 0 < x.eps := by
  have := h.acc_pos
  have hd := this.trans h.acc_lt
  unfold eps RatPair.real
  positivity

theorem eps_lt (h : x.Valid) : x.eps < 1 := by
  exact (div_lt_one (by exact_mod_cast h.acc_pos.trans h.acc_lt : (0 : ℝ) < x.acc.den)).mpr
    (by exact_mod_cast h.acc_lt)

/-- Mass assigned to a mark, including every occurrence in the row. -/
def weight : List Atom → ℝ → ℝ
  | [], _ => 0
  | a :: t, v => (if a.mark.real = v then a.prob.real else 0) + weight t v

theorem weight_nn (r : List Atom) (v : ℝ) : 0 ≤ weight r v := by
  induction r with
  | nil => exact le_rfl
  | cons a r ih =>
    rw [weight]
    apply add_nonneg _ ih
    split
    · unfold RatPair.real
      positivity
    · exact le_rfl

theorem weight_sum (r : List Atom) (s : Finset ℝ)
    (hs : ∀ a ∈ r, a.mark.real ∈ s) (g : ℝ → ℝ) :
    ∑ v ∈ s, weight r v * g v = (r.map fun a => a.prob.real * g a.mark.real).sum := by
  induction r with
  | nil => simp [weight]
  | cons a r ih =>
    have hm := hs a List.mem_cons_self
    specialize ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    simp only [weight, add_mul, sum_add_distrib, ih, List.map_cons, List.sum_cons]
    simp [ite_mul, hm]

/-- The finite instance represented by the rows. -/
def I (h : x.Valid) : Instance x.n := fun i =>
  { support := ((x.row i).map fun a => a.mark.real).toFinset
    mass := weight (x.row i)
    value_nonneg := by
      intro v hv
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      unfold RatPair.real
      positivity
    mass_nonneg := fun v _ => weight_nn _ v
    total := by
      have ht := weight_sum (x.row i) ((x.row i).map fun a => a.mark.real).toFinset
        (fun a ha => List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)) (fun _ => 1)
      simpa using ht.trans (by simpa using h.total i :
        ((x.row i).map fun a => a.prob.real * 1).sum = 1) }

theorem support (h : x.Valid) (i : Fin x.n) :
    (x.I h i).support = ((x.row i).map fun a => a.mark.real).toFinset := rfl

/-- Integration over the aggregated law is summation over the listed atoms. -/
theorem mean (h : x.Valid) (i : Fin x.n) (g : ℝ → ℝ) :
    (x.I h i).mean g = ((x.row i).map fun a => a.prob.real * g a.mark.real).sum :=
  weight_sum _ _ (fun a ha => List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)) g

end
end ListedInput
end ProphetSeparation.EPTAS
