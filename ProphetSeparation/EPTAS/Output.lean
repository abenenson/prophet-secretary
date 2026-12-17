module

public import ProphetSeparation.EPTAS.Encoding
public import ProphetSeparation.Flags.Model

/-!
# Serialized uniform-flag policies

A cell stores the labels still outstanding, the number of anonymous slots, and an
unreduced threshold. Keys are compared as sets. The first matching cell wins.
`Output.rule` interprets the table with a strict prefix and weak suffix test.
The flag budget is independent of the size of the read-only table.
-/

@[expose] public section
namespace ProphetSeparation.EPTAS
open Finset

/-- The terminal and zero-output fraction. -/
def zeroPair : RatPair := ⟨0, 1⟩

/-- A row of the Bellman table. -/
structure Cell where
  key : List ℕ
  slots : ℕ
  value : RatPair
  deriving Repr

/-- Sequential encoding of one row. -/
def Cell.bits (a : Cell) := listBits wordBits a.key + wordBits a.slots + a.value.bits

/-- The serialized table is an association list. -/
abbrev Table := List Cell

/-- First matching entry, with a total default for missing cells. -/
def lookup : Table → Finset ℕ → ℕ → RatPair
  | [], _, _ => zeroPair
  | a :: t, C, l =>
    if a.key.toFinset = C ∧ a.slots = l then a.value else lookup t C l

/-- Successful search, independent of the default value. -/
def Covers (t : Table) (C : Finset ℕ) (l : ℕ) :=
  ∃ a ∈ t, a.key.toFinset = C ∧ a.slots = l

/-- Interpret a list of label indices at a given input size. -/
def labels (n : ℕ) (flags : List ℕ) : Key n :=
  univ.filter fun i => i.val ∈ flags

/-- Stored policy and two endpoints in original units. -/
structure Output where
  reject : Bool
  flags : List ℕ
  b : ℕ
  t : RatPair
  lo : RatPair
  hi : RatPair
  table : Table
  deriving Repr

/-- Used whenever the expected maximum vanishes, including an empty instance. -/
def zeroOutput : Output := ⟨true, [], 0, zeroPair, zeroPair, zeroPair, []⟩

namespace Output
variable (o : Output)

/-- Full serialization size, including one rejection bit and all framing. -/
def bits := 1 + listBits wordBits o.flags + wordBits o.b + o.t.bits + o.lo.bits +
  o.hi.bits + listBits Cell.bits o.table

/-- The fixed designated labels. -/
def K (n : ℕ) := labels n o.flags

/-- Well-formed endpoints, flags, cells and complete table for an active policy. -/
structure Valid (n : ℕ) : Prop where
  t_pos : 0 < o.t.den
  lo_pos : 0 < o.lo.den
  hi_pos : 0 < o.hi.den
  nodup : o.flags.Nodup
  range : ∀ i ∈ o.flags, i < n
  cells : ∀ a ∈ o.table, a.key.Nodup ∧ a.key ⊆ o.flags ∧ a.slots ≤ n ∧ 0 < a.value.den
  covers : o.reject = false → ∀ C ⊆ o.K n, ∀ l ≤ n, Covers o.table (C.image Fin.val) l

/-- Decoder into a flag rule with a zero-based rank and designated arrivals seen so far. -/
noncomputable def rule {n k : ℕ} (hk : (o.K n).card ≤ k) : Flags.Rule n k where
  K := o.K n
  budget := hk
  test r seen i v :=
    if o.reject then false else if n-r ≤ o.b then decide (o.t.real ≤ v) else
      let C := (o.K n \ seen).erase i
      decide ((lookup o.table (C.image Fin.val) (n-r-1-o.b-C.card)).real < v)

end Output

theorem zeroOutput_valid (n : ℕ) : zeroOutput.Valid n := by
  constructor <;> simp [zeroOutput, zeroPair]

@[simp] theorem zeroOutput_bits : zeroOutput.bits = 16 := by decide

@[simp] theorem zeroOutput_K (n : ℕ) : zeroOutput.K n = ∅ := by
  simp [Output.K, labels, zeroOutput]

@[simp] theorem zeroPair_real : zeroPair.real = 0 := by simp [zeroPair, RatPair.real]

variable (t : Table) (C : Finset ℕ) (l : ℕ)

theorem lookup_pos (h : ∀ a ∈ t, 0 < a.value.den) : 0 < (lookup t C l).den := by
  induction t with
  | nil => exact Nat.one_pos
  | cons a t ih =>
    rw [lookup]
    split
    · exact h _ List.mem_cons_self
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem lookup_bits : (lookup t C l).bits ≤ listBits Cell.bits t + 4 := by
  induction t with
  | nil => change zeroPair.bits ≤ 1 + 4; decide
  | cons a t ih =>
    rw [lookup, listBits, Cell.bits]
    split <;> omega

/-- Erase accounting fields on a written fraction. -/
def Fraction.pair (a : Fraction) : RatPair := ⟨a.num, a.den⟩

@[simp] theorem Fraction.pair_real (a : Fraction) : a.pair.real = a.real := rfl

/-- Padded sequential lookup. The query key consists of distinct indices below
`bound`, and its slot is at most `bound`. With `u` the combined table bit length
and index bound plus ten, each of at most `u` rows uses at most `u^2` comparisons
for duplicate elimination and each inclusion scan. Another factor `u` covers
the three passes, slot comparison, loop control, output copy and framing.
The simulated word includes all table bits or one query index. -/
def chargedLookup (bound : ℕ) : Fraction :=
  let u := listBits Cell.bits t + bound + 10
  let v := lookup t C l
  ⟨v.num, v.den, batch (u^4) u⟩

@[simp] theorem chargedLookup_pair (bound : ℕ) :
    (chargedLookup t C l bound).pair = lookup t C l := rfl

@[simp] theorem chargedLookup_real (bound : ℕ) :
    (chargedLookup t C l bound).real = (lookup t C l).real := rfl

theorem chargedLookup_cost (bound : ℕ) :
    (chargedLookup t C l bound).bill.charge ≤ (listBits Cell.bits t + bound + 10)^6 := by
  simp [chargedLookup, batch, ← pow_add]

end ProphetSeparation.EPTAS
