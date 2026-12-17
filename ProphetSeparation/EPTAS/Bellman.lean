module

public import ProphetSeparation.EPTAS.Output
public import ProphetSeparation.Online.Market
public import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact uniform-flag Bellman tables

`buildTable` computes all outstanding designated sets and anonymous counts through
the input length, including unreachable states. A pass at depth k uses only the
previous table, and prepends one entry per key with an admissible slot count.
We keep every row for the output. No ordering or indexing oracle is needed.

The common unit is the reciprocal of k! D^(k+1), where D includes the mixture
divisor, the input common denominator and the terminal price denominator.
Consequently a row can be formed by integer scaling, without rational reduction.
Even at zero light labels we fill the formal anonymous states, using blank offers.

In this model, arithmetic is charged per instrumented operation at actual
operand widths; structural traversal is charged by itemized step counts,
audited against the loops, not derived automatically.
`passSteps` itemizes the traversal allowance. The proof of `run_audit`
checks that each executed pass pays for it alongside the register bill.
-/

@[expose] public section
namespace ProphetSeparation.EPTAS
open Finset Online

/-- Table and the bill accumulated while constructing it. -/
structure Built where
  table : Table
  bill : Bill

/-- Data shared by the passes, with no semantic oracle. -/
structure DP where
  x : ListedInput
  flags : List ℕ
  d : ℕ
  q : RatPair

namespace DP
variable (p : DP)

/-- Designated labels. -/
def K := labels p.x.n p.flags

/-- Anonymous labels. -/
def L := p.Kᶜ

/-- Unit for a single probability, also clearing all mark and price denominators. -/
def D := p.d * p.q.den * max 1 p.L.card

/-- Recursive integer denominator. -/
def unit : ℕ → ℕ
  | 0 => p.D
  | k+1 => (k+1) * p.D * unit k

/-- All keys in the same order as their labels. -/
def keys :=
  ((List.finRange p.x.n).filter fun i => decide (i.val ∈ p.flags)).sublists

/-- Numerator contribution of one outcome, with child numerator v in units of u. -/
def term (u v : ℕ) (a : Atom) :=
  a.prob.num * (p.d * p.q.den / a.prob.den) * max (a.mark.num * (u / a.mark.den)) v

/-- Integral of the maximum against a single listed law. -/
def integral (u v : ℕ) (i : Fin p.x.n) :=
  ((p.x.row i).map (p.term u v)).sum

/-- Read a child numerator by sequential search. -/
def child (t : Table) (C : Key p.x.n) (l : ℕ) :=
  (lookup t (C.image Fin.val) l).num

/-- Unnormalized sum for the labeled arrivals. -/
def named (t : Table) (u : ℕ) (C : Key p.x.n) (l : ℕ) :=
  max 1 p.L.card * ∑ i ∈ C, p.integral u (p.child t (C.erase i) l) i

/-- Anonymous expectation. An empty mixture uses a blank (zero) offer. -/
def light (u v : ℕ) :=
  if p.L.card = 0 then p.D * v else ∑ i ∈ p.L, p.integral u v i

/-- In the absence of anonymous slots there is no anonymous child to read. -/
def anon (t : Table) (u : ℕ) (C : Key p.x.n) (l : ℕ) :=
  if l = 0 then 0 else l * p.light u (p.child t C (l-1))

/-- Average over the arrivals. Division by the depth is absorbed in the denominator. -/
def numerator (t : Table) (C : Key p.x.n) (l : ℕ) : ℕ → ℕ
  | 0 => p.q.num * (p.D / p.q.den)
  | k+1 => p.named t (p.unit k) C l + p.anon t (p.unit k) C l

/-- Serialize the cell for one key at the current depth. -/
def entry (t : Table) (k : ℕ) (s : List (Fin p.x.n)) : Cell :=
  let l := k - s.length
  ⟨s.map Fin.val, l, ⟨p.numerator t s.toFinset l k, p.unit k⟩⟩

/-- Only keys at the right depth emit cells. -/
def layer (t : Table) (k : ℕ) : Table :=
  (p.keys.filter fun s => decide (s.length ≤ k ∧ k - s.length ≤ p.x.n)).map (p.entry t k)

/-- Bit allowance from the actual binary inputs to the table builder. -/
def width := p.x.bits + p.d.size + p.q.num.size + p.q.den.size + 100

/-! ### Register implementation

The natural-number expressions above specify a single layer. The data path below
uses measured register instructions. Shared values are charged once on creation,
then read as inputs at their uses. Label filtering, list traversal and key equality
use the structural block. No division is performed in the accounting fields.
-/

/-- Sum a list of computations, retaining the bills as well as the values. -/
def foldReg {α : Type} (f : α → Reg) : List α → Reg
  | [] => readNat 0
  | a :: s => op (· + ·) (f a) (foldReg f s)

/-- Sequential enumeration, avoiding conversion from an unordered quotient. -/
def indices {n : ℕ} (C : Key n) := (List.finRange n).filter (· ∈ C)

/-- Single comparison instruction, including the tested word. -/
def ifEmpty (n : ℕ) (a b : Unit → Reg) : Reg :=
  let z := op (· - ·) (readNat 1) (readNat n)
  (if z.val = 1 then a () else b ()).before z.bill

/-- Scaled mixture divisor, clamped to one for a blank mixture. -/
def factorR := op max (readNat 1) (readNat p.L.card)

/-- Clear the common denominators. -/
def baseR := op (· * ·) (readNat p.d) (readNat p.q.den)

/-- The depth-zero denominator. -/
def denR := op (· * ·) p.baseR p.factorR

/-- One multiplication chain per denominator. -/
def unitR : ℕ → Reg
  | 0 => p.denR
  | k+1 => op (· * ·) (op (· * ·) (readNat (k+1)) p.denR) (unitR k)

/-- Scale both fields, compare the offer and continuation and weight by probability. -/
def termR (u v : ℕ) (a : Atom) : Reg :=
  let prob := op (· * ·) (readNat a.prob.num) (op (· / ·) p.baseR (readNat a.prob.den))
  let mark := op (· * ·) (readNat a.mark.num) (op (· / ·) (readNat u) (readNat a.mark.den))
  op (· * ·) prob (op max mark (readNat v))

/-- Read the law and accumulate the weighted maxima. -/
def integralR (u v : ℕ) (i : Fin p.x.n) := foldReg (p.termR u v) (p.x.row i)

/-- Process every possible named arrival. -/
def namedR (t : Table) (u : ℕ) (C : Key p.x.n) (l : ℕ) :=
  op (· * ·) p.factorR (foldReg
    (fun i => p.integralR u (p.child t (C.erase i) l) i) (indices C))

/-- Process the anonymous law, using the blank transition when empty. -/
def lightR (u v : ℕ) :=
  ifEmpty p.L.card (fun _ => op (· * ·) p.denR (readNat v))
    (fun _ => foldReg (p.integralR u v) (indices p.L))

/-- Read the anonymous child only when a slot is active. -/
def anonR (t : Table) (u : ℕ) (C : Key p.x.n) (l : ℕ) :=
  ifEmpty l (fun _ => readNat 0) fun _ =>
    let j := op (· - ·) (readNat l) (readNat 1)
    (op (· * ·) (readNat l) (p.lightR u (p.child t C j.val))).before j.bill

/-- Compute both contributions using the same measured child denominator. -/
def numeratorR (t : Table) (C : Key p.x.n) (l : ℕ) : ℕ → Reg
  | 0 => op (· * ·) (readNat p.q.num) (op (· / ·) p.denR (readNat p.q.den))
  | k+1 =>
    let u := p.unitR k
    (op (· + ·) (p.namedR t u.val C l) (p.anonR t u.val C l)).before u.bill

/-- Write a cell. The two integers are unreduced and are copied verbatim. -/
def emit (t : Table) (k : ℕ) (s : List (Fin p.x.n)) : Cell × Bill :=
  let l := op (· - ·) (readNat k) (readNat s.length)
  let a := p.numeratorR t s.toFinset l.val k
  let b := p.unitR k
  (⟨s.map Fin.val, l.val, ⟨a.val, b.val⟩⟩, (l.bill.seq a.bill).seq b.bill)

/-- A single traversal computes the list of cells and sequences their bills. -/
def generate (t : Table) (k : ℕ) : List (List (Fin p.x.n)) → Built
  | [] => ⟨[], batch 0 1⟩
  | s :: ss =>
    let a := p.emit t k s
    let b := generate t k ss
    ⟨a.1 :: b.table, a.2.seq b.bill⟩

/-- The measured layer. -/
def layerR (t : Table) (k : ℕ) : Built :=
  p.generate t k (p.keys.filter fun s => decide (s.length ≤ k ∧ k - s.length ≤ p.x.n))

@[simp] theorem foldReg_val {α : Type} (f : α → Reg) (s : List α) :
    (foldReg f s).val = (s.map fun a => (f a).val).sum := by
  induction s <;> simp [foldReg, *]

@[simp] theorem ifEmpty_val (n : ℕ) (a b : Unit → Reg) :
    (ifEmpty n a b).val = if n = 0 then (a ()).val else (b ()).val := by
  cases n <;> simp [ifEmpty]

theorem indices_sum {n : ℕ} (C : Key n) (f : Fin n → ℕ) :
    ((indices C).map f).sum = ∑ i ∈ C, f i := by
  have hn : (indices C).Nodup := (List.nodup_finRange _).filter _
  have he : (indices C).toFinset = C := by ext; simp [indices]
  rw [← List.sum_toFinset f hn, he]

@[simp] theorem unitR_val (k : ℕ) : (p.unitR k).val = p.unit k := by
  induction k <;> simp [unitR, denR, baseR, factorR, unit, D, *]

@[simp] theorem integralR_val (u v : ℕ) (i : Fin p.x.n) :
    (p.integralR u v i).val = p.integral u v i := by
  rw [integralR, foldReg_val]
  rfl

@[simp] theorem numeratorR_val (t : Table) (C : Key p.x.n) (l k : ℕ) :
    (p.numeratorR t C l k).val = p.numerator t C l k := by
  cases k <;>
    simp [numeratorR, numerator, namedR, anonR, lightR, named, anon, light,
      denR, baseR, factorR, D, indices_sum]

@[simp] theorem emit_cell (t : Table) (k : ℕ) (s : List (Fin p.x.n)) :
    (p.emit t k s).1 = p.entry t k s := by simp [emit, entry]

@[simp] theorem generate_table (t : Table) (k : ℕ) (s : List (List (Fin p.x.n))) :
    (p.generate t k s).table = s.map (p.entry t k) := by
  induction s <;> simp [generate, *]

@[simp] theorem layerR_table (t : Table) (k : ℕ) : (p.layerR t k).table = p.layer t k := by
  simp [layerR, layer]

/-- Traversal allowance for generating keys, computing linear lookups, reading
the flags and rows and writing the cells. Register arithmetic is additional. -/
def structureBill (t : Table) :=
  batch ((p.keys.length + 1) * (t.length + 1) * (listBits wordBits p.flags + 1) *
    p.width^8) (p.width^4)

/-- The cells and arithmetic charge come from the same traversal. -/
def pass (b : Built) (k : ℕ) : Built :=
  let r := p.layerR b.table k
  ⟨r.table ++ b.table, b.bill.seq ((p.structureBill b.table).seq r.bill)⟩

@[simp] theorem pass_table (b : Built) (k : ℕ) :
    (p.pass b k).table = p.layer b.table k ++ b.table := by
  simp [pass]

/-- Cumulative table through the specified depth. -/
def run : ℕ → Built
  | 0 => p.pass ⟨[], batch 0 1⟩ 0
  | k+1 => p.pass (run k) (k+1)

/-- Validity conditions on the arithmetic parameters. -/
structure Good : Prop where
  valid : p.x.Valid
  dpos : 0 < p.d
  clears : ∀ i a, a ∈ p.x.row i → a.mark.den ∣ p.d ∧ a.prob.den ∣ p.d
  qpos : 0 < p.q.den

theorem unit_eq (k : ℕ) : p.unit k = k.factorial * p.D^(k+1) := by
  induction k with
  | zero => simp [unit]
  | succ k ih => rw [unit, ih, Nat.factorial_succ, pow_succ _ (k+1)]; ring

theorem D_dvd (k : ℕ) : p.D ∣ p.unit k := by
  cases k with
  | zero => exact dvd_refl _
  | succ k => rw [unit]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem d_dvd (k : ℕ) : p.d ∣ p.unit k :=
  dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (p.D_dvd k)

theorem D_pos (h : p.Good) : 0 < p.D := by
  have := h.dpos
  have := h.qpos
  unfold D
  positivity

theorem unit_pos (h : p.Good) (k : ℕ) : 0 < p.unit k := by
  rw [unit_eq]
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (p.D_pos h) _)

/-- The market implemented by this input and designation. -/
noncomputable def market (h : p.Good) : Online.Market p.x.n :=
  ⟨p.x.I h.valid, p.L, p.q.real, by unfold RatPair.real; positivity⟩

private theorem term_cast (h : p.Good) (k v : ℕ) (y : ℝ)
    (hv : (v : ℝ) = p.unit k * y) (i : Fin p.x.n) (a : Atom) (ha : a ∈ p.x.row i) :
    (p.term (p.unit k) v a : ℝ) =
      (p.d * (p.q.den : ℝ) * p.unit k) * (a.prob.real * max a.mark.real y) := by
  obtain ⟨hm, hp⟩ := h.clears i a ha
  obtain ⟨hmp, hpp⟩ := h.valid.den i a ha
  have hu : (0 : ℝ) ≤ p.unit k := by positivity
  simp only [term, Nat.cast_mul, Nat.cast_max,
    Nat.cast_div (dvd_mul_of_dvd_left hp p.q.den) (by positivity : (a.prob.den : ℝ) ≠ 0),
    Nat.cast_div (hm.trans (p.d_dvd k)) (by positivity : (a.mark.den : ℝ) ≠ 0), hv,
    RatPair.real]
  rw [show (a.mark.num : ℝ) * (p.unit k / (a.mark.den : ℝ)) =
    p.unit k * ((a.mark.num : ℝ) / a.mark.den) by ring, ← mul_max_of_nonneg _ _ hu]
  ring

theorem integral_cast (h : p.Good) (k v : ℕ) (y : ℝ)
    (hv : (v : ℝ) = p.unit k * y) (i : Fin p.x.n) :
    (p.integral (p.unit k) v i : ℝ) =
      (p.d * (p.q.den : ℝ) * p.unit k) * T (p.x.I h.valid i) y := by
  rw [integral, T, p.x.mean]
  generalize he : p.x.row i = r
  have hs : ∀ a ∈ r, a ∈ p.x.row i := by simp [he]
  clear he
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, mul_add,
      p.term_cast h k v y hv i a (hs _ List.mem_cons_self)]
    exact congrArg (_ + ·) (ih fun b hb => hs b (List.mem_cons_of_mem _ hb))

theorem light_cast (h : p.Good) (k v : ℕ) (y : ℝ)
    (hy : 0 ≤ y) (hv : (v : ℝ) = p.unit k * y) :
    (p.light (p.unit k) v : ℝ) = p.D * (p.unit k : ℝ) * T (p.market h).Q y := by
  by_cases he : p.L.card = 0
  · simp [light, he, Online.Market.Q, market, T, max_eq_right hy, hv, mul_assoc]
  have hl := Nat.pos_of_ne_zero he
  rw [light, ite_eq_right he, Nat.cast_sum]
  have hq : (p.market h).Q = Flags.mixture (p.x.I h.valid) p.L hl := by
    unfold Online.Market.Q
    exact dite_eq_left (show 0 < (p.market h).L.card from hl)
  rw [hq, T, Flags.mixture_mean]
  simp_rw [p.integral_cast h k v y hv, T]
  rw [← mul_sum, D, max_eq_right hl]
  push_cast
  field_simp

/-- Every covered child numerator on the requested depth has its intended scale. -/
def Exact (h : p.Good) (t : Table) (k : ℕ) : Prop :=
  ∀ C ⊆ p.K, ∀ l ≤ p.x.n, C.card + l = k →
    (p.child t C l : ℝ) = p.unit k * (p.market h).W C l

theorem numerator_cast (h : p.Good) (t : Table) (k : ℕ)
    (prev : ∀ j, k = j+1 → p.Exact h t j)
    (C : Key p.x.n) (hc : C ⊆ p.K) (l : ℕ) (hl : l ≤ p.x.n) (hk : C.card + l = k) :
    (p.numerator t C l k : ℝ) = p.unit k * (p.market h).W C l := by
  cases k with
  | zero =>
    have hq : p.q.den ∣ p.D := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hp := h.qpos
    rw [show C = ∅ from card_eq_zero.mp (by omega), show l = 0 by omega, Online.Market.empty,
      numerator, unit, Nat.cast_mul, Nat.cast_div hq (by positivity)]
    change _ = (p.D : ℝ) * p.q.real
    unfold RatPair.real
    ring
  | succ k =>
    have hn : (p.named t (p.unit k) C l : ℝ) = p.D * (p.unit k : ℝ) *
        ∑ i ∈ C, T ((p.market h).I i) ((p.market h).W (C.erase i) l) := by
      rw [named, Nat.cast_mul, Nat.cast_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hp := card_pos.mpr ⟨i,hi⟩
      have hv := prev k rfl _ ((erase_subset i C).trans hc) l hl
        (by rw [card_erase_of_mem hi]; omega)
      rw [p.integral_cast h _ _ _ hv, D, Nat.cast_mul, Nat.cast_mul]
      change _ = _ * T (p.x.I h.valid i) _
      ring
    have ha : (p.anon t (p.unit k) C l : ℝ) = p.D * (p.unit k : ℝ) *
        (l * T (p.market h).Q ((p.market h).W C (l-1))) := by
      by_cases hz : l = 0
      · simp [anon, hz]
      have hv := prev k rfl C hc (l-1) (by omega) (by omega)
      rw [anon, ite_eq_right hz, Nat.cast_mul, p.light_cast h _ _ _
        ((p.market h).nn _ _) hv]
      ring
    rw [numerator, Nat.cast_add, hn, ha, ← mul_add, ← Online.Market.row, unit,
      Nat.cast_mul, Nat.cast_mul, ← Nat.cast_add, hk]
    ring

/-- The cell stores a valid key and the exact scaled Bellman value. -/
def Sound (h : p.Good) (a : Cell) : Prop :=
  a.key.Nodup ∧ a.key ⊆ p.flags ∧ a.slots ≤ p.x.n ∧
  ∃ C ⊆ p.K, a.key.toFinset = C.image Fin.val ∧
    a.value.den = p.unit (C.card + a.slots) ∧
    (a.value.num : ℝ) = p.unit (C.card + a.slots) * (p.market h).W C a.slots

theorem lookup_mem {t : Table} {C : Finset ℕ} {l : ℕ} (hc : Covers t C l) :
    ∃ a ∈ t, a.key.toFinset = C ∧ a.slots = l ∧ lookup t C l = a.value := by
  induction t with
  | nil => simp [Covers] at hc
  | cons a t ih =>
    rw [lookup]
    split
    next ha => exact ⟨_, List.mem_cons_self, ha.1, ha.2, rfl⟩
    next ha =>
      have ht : Covers t C l := by
        obtain ⟨b,hb,h⟩ := hc
        rcases List.mem_cons.mp hb with rfl | hb
        · contradiction
        exact ⟨_, hb, h⟩
      obtain ⟨b,hb,h⟩ := ih ht
      exact ⟨_, List.mem_cons_of_mem _ hb, h⟩

theorem lookup_eq (h : p.Good) (t : Table) (hs : ∀ a ∈ t, p.Sound h a)
    (C : Key p.x.n) (l : ℕ) (hc : Covers t (C.image Fin.val) l) :
    (lookup t (C.image Fin.val) l).den = p.unit (C.card+l) ∧
    (p.child t C l : ℝ) = p.unit (C.card+l) * (p.market h).W C l := by
  obtain ⟨a, ha, he, rfl, hv⟩ := lookup_mem hc
  obtain ⟨_, _, _, B, _, hb, hd, hn⟩ := hs a ha
  have e : B = C := Finset.image_injective Fin.val_injective (hb.symm.trans he)
  subst B
  rw [child, hv]
  exact ⟨hd, hn⟩

theorem key_ok {s : List (Fin p.x.n)} (hs : s ∈ p.keys) :
    s.Nodup ∧ s.toFinset ⊆ p.K := by
  have sub := List.mem_sublists.mp hs
  refine ⟨((List.nodup_finRange _).filter _).sublist sub, ?_⟩
  intro i hi
  have := sub.subset (List.mem_toFinset.mp hi)
  simpa [K, labels] using this

theorem key_exists (C : Key p.x.n) (hc : C ⊆ p.K) :
    ∃ s ∈ p.keys, s.toFinset = C := by
  let b := (List.finRange p.x.n).filter fun i => decide (i.val ∈ p.flags)
  refine ⟨b.filter (· ∈ C), List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  have hh : i ∈ C → i.val ∈ p.flags := fun hi => (mem_filter.mp (hc hi)).2
  simpa [b] using hh

theorem key_image (s : List (Fin p.x.n)) :
    (s.map Fin.val).toFinset = s.toFinset.image Fin.val := by
  ext i
  simp

theorem layer_sound (h : p.Good) (t : Table) (k : ℕ)
    (prev : ∀ j, k = j+1 → p.Exact h t j) (a : Cell) (ha : a ∈ p.layer t k) :
    p.Sound h a := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hs, hle⟩ := List.mem_filter.mp hs
  obtain ⟨hs₁, hs₂⟩ := of_decide_eq_true hle
  obtain ⟨hnd, hc⟩ := p.key_ok hs
  have hk : s.toFinset.card + (k - s.length) = k := by
    rw [List.toFinset_card_of_nodup hnd]; omega
  refine ⟨hnd.map Fin.val_injective, ?_, hs₂, s.toFinset, hc, p.key_image s, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact (mem_filter.mp (hc (List.mem_toFinset.mpr hj))).2
  · simp only [entry, hk]
  · simp only [entry, hk]
    exact p.numerator_cast h t k prev _ hc _ hs₂ hk

theorem layer_covers (t : Table) (C : Key p.x.n) (hc : C ⊆ p.K)
    (l : ℕ) (hl : l ≤ p.x.n) : Covers (p.layer t (C.card+l)) (C.image Fin.val) l := by
  obtain ⟨s, hs, rfl⟩ := p.key_exists C hc
  have hlen := List.toFinset_card_of_nodup (p.key_ok hs).1
  refine ⟨_, List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, ?_⟩, rfl⟩, p.key_image s, ?_⟩
  · exact decide_eq_true (by omega)
  · simp [entry, hlen]

/-- Layers are sound and the table includes every cell through the given depth. -/
structure Through (h : p.Good) (t : Table) (k : ℕ) : Prop where
  sound : ∀ a ∈ t, p.Sound h a
  covers : ∀ C ⊆ p.K, ∀ l ≤ p.x.n, C.card + l ≤ k → Covers t (C.image Fin.val) l

theorem run_through (h : p.Good) (k : ℕ) : p.Through h (p.run k).table k := by
  induction k with
  | zero =>
    constructor
    · simpa [run, pass_table] using p.layer_sound h [] 0 (by intros; omega)
    · intro C hc l hl hk
      have he : C.card + l = 0 := by omega
      simpa [run, pass_table, he] using p.layer_covers [] C hc l hl
  | succ k ih =>
    have prev : ∀ j, k+1 = j+1 → p.Exact h (p.run k).table j := by
      intro j hj C hc l hl he
      have he' : C.card + l ≤ k := by omega
      rw [← he]
      exact (p.lookup_eq h _ ih.sound _ _ (ih.covers C hc l hl he')).2
    constructor
    · intro a ha
      rw [run, pass_table] at ha
      rcases List.mem_append.mp ha with hnew | hold
      · exact p.layer_sound h _ _ prev _ hnew
      · exact ih.sound _ hold
    · intro C hc l hl hk
      rw [run, pass_table]
      by_cases he : C.card + l = k+1
      · have cover := p.layer_covers (p.run k).table C hc l hl
        rw [he] at cover
        obtain ⟨a, ha, hs⟩ := cover
        exact ⟨_, List.mem_append_left _ ha, hs⟩
      · obtain ⟨a, ha, hs⟩ := ih.covers C hc l hl (by omega)
        exact ⟨_, List.mem_append_right _ ha, hs⟩

theorem through_all (h : p.Good) :
    p.Through h (p.run (2*p.x.n)).table (2*p.x.n) :=
  p.run_through h _

theorem depth_le (C : Key p.x.n) (l : ℕ) (hl : l ≤ p.x.n) : C.card + l ≤ 2*p.x.n := by
  have hc : C.card ≤ p.x.n := by simpa using C.card_le_univ
  omega

end DP

/-- Enumerate the whole table by depth through the maximum possible sum
of outstanding designated labels and anonymous slots. -/
def buildTable (x : ListedInput) (flags : List ℕ) (d : ℕ) (q : RatPair) : Built :=
  (DP.mk x flags d q).run (2*x.n)

/-- Unreduced common denominator at every depth. -/
theorem buildTable_den (x : ListedInput) (flags : List ℕ) (d : ℕ) (q : RatPair)
    (h : x.Valid) (hd : 0 < d)
    (ha : ∀ i a, a ∈ x.row i → a.mark.den ∣ d ∧ a.prob.den ∣ d) (hq : 0 < q.den) :
    let K := labels x.n flags
    let D := d * q.den * max 1 Kᶜ.card
    ∀ C ⊆ K, ∀ l ≤ x.n, (lookup (buildTable x flags d q).table (C.image Fin.val) l).den =
      (C.card+l).factorial * D^(C.card+l+1) := by
  let p := DP.mk x flags d q
  have hg : p.Good := ⟨h, hd, ha, hq⟩
  have ht := p.through_all hg
  intro K D C hc l hl
  exact (p.lookup_eq hg _ ht.sound C l
    (ht.covers C hc l hl (p.depth_le C l hl))).1.trans (p.unit_eq _)

/-- Every stored cell is well formed. Every requested state is present and
decodes to the original market's Bellman value. -/
theorem buildTable_spec (x : ListedInput) (flags : List ℕ) (d : ℕ) (q : RatPair)
    (h : x.Valid) (hd : 0 < d)
    (ha : ∀ i a, a ∈ x.row i → a.mark.den ∣ d ∧ a.prob.den ∣ d) (hq : 0 < q.den) :
    let K := labels x.n flags
    let m : Online.Market x.n := ⟨x.I h, Kᶜ, q.real, by unfold RatPair.real; positivity⟩
    let t := (buildTable x flags d q).table
    (∀ a ∈ t, a.key.Nodup ∧ a.key ⊆ flags ∧ a.slots ≤ x.n ∧ 0 < a.value.den) ∧
    (∀ C ⊆ K, ∀ l ≤ x.n, Covers t (C.image Fin.val) l) ∧
    (∀ C ⊆ K, ∀ l ≤ x.n, (lookup t (C.image Fin.val) l).real = m.W C l) := by
  let p := DP.mk x flags d q
  have hg : p.Good := ⟨h, hd, ha, hq⟩
  have ht := p.through_all hg
  intro K m t
  have cover : ∀ C ⊆ K, ∀ l ≤ x.n, Covers t (C.image Fin.val) l :=
    fun C hc l hl => ht.covers C hc l hl (p.depth_le C l hl)
  refine ⟨?_, cover, ?_⟩
  · intro a ha'
    obtain ⟨h₁, h₂, h₃, C, _, _, he, _⟩ := ht.sound a ha'
    exact ⟨h₁, h₂, h₃, he.symm ▸ p.unit_pos hg _⟩
  · intro C hc l hl
    obtain ⟨hden, hn⟩ := p.lookup_eq hg _ ht.sound C l (cover C hc l hl)
    change (p.child t C l : ℝ) / (lookup t (C.image Fin.val) l).den = _
    change (p.child t C l : ℝ) = _ at hn
    change (lookup t (C.image Fin.val) l).den = _ at hden
    rw [hn, hden, mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast (p.unit_pos hg _).ne')]
    rfl

namespace DP
variable (p : DP)

section Size

private theorem sz_nat (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self

private theorem sz_mul {a b u v : ℕ} (ha : a.size ≤ u) (hb : b.size ≤ v) :
    (a*b).size ≤ u + v := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp ha) (Nat.size_le.mp hb)

private theorem sz_div {a u : ℕ} (ha : a.size ≤ u) (b : ℕ) :
    (a/b).size ≤ u := (Nat.size_le_size (Nat.div_le_self a b)).trans ha

private theorem sz_add {a b w : ℕ} (ha : a.size ≤ w) (hb : b.size ≤ w) :
    (a+b).size ≤ w+1 := by
  rw [Nat.size_le, pow_succ, mul_two]
  exact Nat.add_lt_add (Nat.size_le.mp ha) (Nat.size_le.mp hb)

private theorem sz_max {a b w : ℕ} (ha : a.size ≤ w) (hb : b.size ≤ w) :
    (max a b).size ≤ w := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem sz_list {α : Type} {s : List α} {f : α → ℕ} {u : ℕ}
    (h : ∀ i ∈ s, (f i).size ≤ u) : (s.map f).sum.size ≤ u + s.length := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, ← add_assoc]
    exact sz_add ((h a List.mem_cons_self).trans (Nat.le_add_right _ _))
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

private theorem sz_sum {α : Type} {s : Finset α} {f : α → ℕ} {u : ℕ}
    (h : ∀ i ∈ s, (f i).size ≤ u) : (∑ i ∈ s, f i).size ≤ u + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, ← add_assoc]
    exact sz_add ((h a (mem_insert_self _ _)).trans (Nat.le_add_right _ _))
      (ih fun i hi => h i (mem_insert_of_mem hi))

theorem w100 : 100 ≤ p.width := Nat.le_add_left _ _

theorem bits_le : p.x.bits ≤ p.width := by unfold width; omega

theorem n_le : p.x.n ≤ p.width := p.x.n_le_bits.trans p.bits_le

theorem card_le (C : Key p.x.n) : C.card ≤ p.width := by
  exact (show C.card ≤ p.x.n by simpa using C.card_le_univ).trans p.n_le

theorem d_size : (p.d*p.q.den).size ≤ p.width :=
  (sz_mul (le_refl _) (le_refl _)).trans (by unfold width; omega)

theorem H_size : (max 1 p.L.card).size ≤ p.width := by
  apply (sz_nat _).trans
  exact max_le (by have := p.w100; omega) (p.card_le _)

theorem D_size : p.D.size ≤ 2*p.width := by
  rw [two_mul]
  exact sz_mul p.d_size p.H_size

/-- Number of bits allowed for either field of a depth-k entry. -/
def room (k : ℕ) := (k+1) * (12*p.width)

theorem unit_size (k : ℕ) (hk : k ≤ 2*p.x.n) : (p.unit k).size ≤ p.room k := by
  induction k with
  | zero =>
    rw [unit, room, zero_add, one_mul]
    exact p.D_size.trans (by omega)
  | succ k ih =>
    have hs := sz_mul (sz_mul (sz_nat (k+1)) p.D_size) (ih (by omega))
    rw [unit]
    apply hs.trans
    rw [room, room, Nat.succ_mul (k+1) (12*p.width)]
    have := p.n_le
    omega

theorem term_size (u v w : ℕ) (hu : u.size ≤ w) (hv : v.size ≤ w)
    (i : Fin p.x.n) (a : Atom) (ha : a ∈ p.x.row i) :
    (p.term u v a).size ≤ w + 3*p.width := by
  have hs := (p.x.atom_bits_le i a ha).trans p.bits_le
  unfold Atom.bits RatPair.bits wordBits at hs
  have h₁ := sz_mul (show a.prob.num.size ≤ p.width by omega) (sz_div p.d_size a.prob.den)
  have h₂ := sz_mul (show a.mark.num.size ≤ p.width by omega) (sz_div hu a.mark.den)
  exact (sz_mul h₁ (sz_max h₂ (hv.trans (Nat.le_add_left _ _)))).trans (by omega)

theorem integral_size (u v w : ℕ) (hu : u.size ≤ w) (hv : v.size ≤ w) (i : Fin p.x.n) :
    (p.integral u v i).size ≤ w + 4*p.width := by
  have := (p.x.row_length_le_bits i).trans p.bits_le
  exact (sz_list (p.term_size u v w hu hv i)).trans (by omega)

theorem light_size (u v w : ℕ) (hu : u.size ≤ w) (hv : v.size ≤ w) :
    (p.light u v).size ≤ w + 5*p.width := by
  unfold light
  split
  · exact (sz_mul p.D_size hv).trans (by omega)
  · have := p.card_le p.L
    exact (sz_sum (s := p.L) (fun i _ => p.integral_size u v w hu hv i)).trans (by omega)

/-- Uniform bit bound for all entries of an old table. -/
def Fits (t : Table) (w : ℕ) : Prop :=
  ∀ a ∈ t, a.value.num.size ≤ w ∧ a.value.den.size ≤ w

theorem child_size {t : Table} {w : ℕ} (ht : Fits t w) (C : Key p.x.n) (l : ℕ) :
    (p.child t C l).size ≤ w := by
  unfold child
  induction t with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [lookup]
    split
    · exact (ht a List.mem_cons_self).1
    · exact ih (fun b hb => ht b (List.mem_cons_of_mem _ hb))

theorem named_size {t : Table} {w u : ℕ} (ht : Fits t w) (hu : u.size ≤ w)
    (C : Key p.x.n) (l : ℕ) : (p.named t u C l).size ≤ w + 6*p.width := by
  have hs := sz_sum (s := C) (fun i _ =>
    p.integral_size u _ w hu (p.child_size ht (C.erase i) l) i)
  have := p.card_le C
  exact (sz_mul p.H_size hs).trans (by omega)

theorem anon_size {t : Table} {w u : ℕ} (ht : Fits t w) (hu : u.size ≤ w)
    (C : Key p.x.n) (l : ℕ) (hl : l ≤ p.x.n) :
    (p.anon t u C l).size ≤ w + 6*p.width := by
  unfold anon
  split
  · simp
  · have := p.n_le
    exact (sz_mul (sz_nat l) (p.light_size u _ w hu (p.child_size ht C (l-1)))).trans
      (by omega)

theorem numerator_size (t : Table) (k : ℕ) (hk : k ≤ 2*p.x.n)
    (ht : ∀ j, k = j+1 → Fits t (p.room j))
    (C : Key p.x.n) (l : ℕ) (hl : l ≤ p.x.n) :
    (p.numerator t C l k).size ≤ p.room k := by
  cases k with
  | zero =>
    have hq : p.q.num.size ≤ p.width := by unfold width; omega
    rw [numerator, room, zero_add, one_mul]
    exact (sz_mul hq (sz_div p.D_size _)).trans (by omega)
  | succ k =>
    have hu := p.unit_size k (by omega)
    have hn := p.named_size (ht k rfl) hu C l
    have ha := p.anon_size (ht k rfl) hu C l hl
    rw [numerator]
    apply (sz_add hn ha).trans
    rw [room, room, Nat.succ_mul (k+1) (12*p.width)]
    have := p.w100
    omega

theorem layer_fits (t : Table) (k : ℕ) (hk : k ≤ 2*p.x.n)
    (ht : ∀ j, k = j+1 → Fits t (p.room j)) : Fits (p.layer t k) (p.room k) := by
  intro a ha
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  have hl := (of_decide_eq_true (List.mem_filter.mp hs).2).2
  exact ⟨p.numerator_size t k hk ht _ _ hl, p.unit_size k hk⟩

theorem run_fits (k : ℕ) (hk : k ≤ 2*p.x.n) : Fits (p.run k).table (p.room k) := by
  induction k with
  | zero => simpa [run, pass_table] using p.layer_fits [] 0 hk (by intros; omega)
  | succ k ih =>
    specialize ih (by omega)
    have ht : ∀ j, k+1 = j+1 → Fits (p.run k).table (p.room j) := by
      intro j hj
      rwa [show j = k by omega]
    intro a ha
    rw [run, pass_table] at ha
    rcases List.mem_append.mp ha with hnew | hold
    · exact p.layer_fits _ _ hk ht _ hnew
    · have he : p.room k ≤ p.room (k+1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact ⟨(ih _ hold).1.trans he, (ih _ hold).2.trans he⟩

/-- The padded word size dominates all fields through the final pass. -/
theorem room_le {k : ℕ} (hk : k ≤ 2*p.x.n) : p.room k ≤ 36*p.width^2 := by
  have := p.w100
  have := p.n_le
  calc
    _ ≤ (3*p.width) * (12*p.width) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem room_fits {k : ℕ} (hk : k ≤ 2*p.x.n) : p.room k + 1 ≤ p.width^4 := by
  have := p.room_le hk
  have hw := p.w100
  have hh : 100 ≤ p.width ^ 2 := by nlinarith
  nlinarith [Nat.mul_le_mul_left (p.width^2) hh]

theorem key_count : p.keys.length = 2^p.K.card := by
  let b := (List.finRange p.x.n).filter (fun i => decide (i.val ∈ p.flags))
  have h : b.toFinset = p.K := by ext; simp [b, K, labels]
  change b.sublists.length = _
  rw [List.length_sublists, ← h, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]

theorem keys_le : p.keys.length ≤ 2^p.flags.length := by
  rw [key_count]
  apply Nat.pow_le_pow_right (by decide)
  have hi : p.K.card ≤ p.flags.toFinset.card := by
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro i hi
    exact List.mem_toFinset.mpr (mem_filter.mp hi).2
  exact hi.trans (List.toFinset_card_le _)

theorem layer_length (t : Table) (k : ℕ) : (p.layer t k).length ≤ p.keys.length := by
  rw [layer, List.length_map]
  exact List.length_filter_le _ _

theorem run_length (k : ℕ) : (p.run k).table.length ≤ (k+1)*p.keys.length := by
  induction k with
  | zero => simpa [run, pass_table] using p.layer_length [] 0
  | succ k ih =>
    simp only [run, pass_table, List.length_append, Nat.succ_mul (k+1), add_comm _ p.keys.length]
    exact Nat.add_le_add (p.layer_length _ _) ih

/-- A row key has at most n indices strictly below n. -/
def Bounded (a : Cell) :=
  a.key.length ≤ p.x.n ∧ (∀ i ∈ a.key, i < p.x.n) ∧ a.slots ≤ p.x.n

theorem layer_bounded (t : Table) (k : ℕ) (a : Cell) (ha : a ∈ p.layer t k) :
    p.Bounded a := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hs, hle⟩ := List.mem_filter.mp hs
  have hn := (p.key_ok hs).1
  refine ⟨?_, ?_, (of_decide_eq_true hle).2⟩
  · simpa [entry, List.toFinset_card_of_nodup hn] using s.toFinset.card_le_univ
  · intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact j.isLt

theorem run_bounded (k : ℕ) (a : Cell) (ha : a ∈ (p.run k).table) : p.Bounded a := by
  induction k with
  | zero =>
    apply p.layer_bounded [] 0
    simpa [run, pass_table] using ha
  | succ k ih =>
    rw [run, pass_table] at ha
    rcases List.mem_append.mp ha with h | h
    · exact p.layer_bounded _ _ _ h
    · exact ih h

theorem labels_bits {s : List ℕ} (hlen : s.length ≤ p.x.n)
    (hr : ∀ i ∈ s, i < p.x.n) : listBits wordBits s ≤ 5*p.width^2 := by
  have hw := p.w100
  have hn := p.n_le
  have h : ∀ i ∈ s, wordBits i ≤ 2*p.width + 1 := by
    intro i hi
    have := hr i hi
    have := sz_nat i
    unfold wordBits
    omega
  apply (listBits_le _ _ h).trans
  have hm := Nat.mul_le_mul_right (1 + (2*p.width + 1)) (hlen.trans hn)
  nlinarith

theorem cell_bits (k : ℕ) (hk : k ≤ 2*p.x.n) (a : Cell) (ha : a ∈ (p.run k).table) :
    a.bits ≤ 160*p.width^2 := by
  obtain ⟨hl, hr, hs⟩ := p.run_bounded k a ha
  have hb := p.labels_bits hl hr
  obtain ⟨hn, hd⟩ := p.run_fits k hk a ha
  have hw := p.w100
  have hm := (sz_nat a.slots).trans (hs.trans p.n_le)
  have hu := p.room_le hk
  unfold Cell.bits RatPair.bits wordBits
  unfold wordBits at hb
  nlinarith

/-- Convenient polynomial argument, including the subset count. -/
def scaleArg := p.x.bits + p.d.size + p.q.num.size + p.q.den.size + 2^p.flags.length + 100

theorem width_le : p.width ≤ p.scaleArg := by
  exact Nat.add_le_add_right (Nat.le_add_right _ _) _

theorem scale_lb : 100 ≤ p.scaleArg := p.w100.trans p.width_le

theorem count_le : p.keys.length + 1 ≤ p.scaleArg := by
  have := p.keys_le
  unfold scaleArg
  omega

theorem pass_count {k : ℕ} (hk : k ≤ 2*p.x.n) : k+1 ≤ p.scaleArg^2 := by
  have := p.n_le.trans p.width_le
  have := p.scale_lb
  nlinarith

theorem length_le {k : ℕ} (hk : k ≤ 2*p.x.n) :
    (p.run k).table.length + 1 ≤ p.scaleArg^3 := by
  have hm := Nat.mul_le_mul (p.pass_count hk) p.count_le
  rw [pow_succ]
  have := p.run_length k
  rw [mul_add, mul_one] at hm
  omega

theorem table_bits {k : ℕ} (hk : k ≤ 2*p.x.n) :
    listBits Cell.bits (p.run k).table ≤ p.scaleArg^7 := by
  have hw := p.scale_lb
  have hw' := p.width_le
  have hu : 1 + 160*p.width^2 ≤ p.scaleArg^4 := by
    have hl : 161 ≤ p.scaleArg^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (p.scaleArg^2) hl]
  apply (listBits_le _ _ (p.cell_bits k hk)).trans
  have hm := Nat.mul_le_mul (p.length_le hk) hu
  rw [← pow_add, add_mul, one_mul] at hm
  exact (Nat.add_le_add_left (Nat.le_add_right 1 (160*p.width^2)) _).trans hm

theorem flag_bits (hf : p.flags.Nodup) (hr : ∀ i ∈ p.flags, i < p.x.n) :
    listBits wordBits p.flags + 1 ≤ p.scaleArg^3 := by
  have hn : p.flags.length ≤ p.x.n := by
    rw [← List.toFinset_card_of_nodup hf, ← card_range p.x.n]
    exact card_le_card fun i hi => mem_range.mpr (hr i (List.mem_toFinset.mp hi))
  have hh := p.labels_bits hn hr
  have hw := p.scale_lb
  have := p.width_le
  nlinarith [Nat.mul_le_mul_left (p.scaleArg^2) hw]

/-! ### Register visits and widths -/

open Measured

private theorem divide {a b : Reg} {i j w z : ℕ} (ha : a.Fits i w) (hb : b.Fits j z)
    (hz : z ≤ w) : (op (· / ·) a b).Fits (i+j+1) w :=
  ha.bin hb le_rfl hz (sz_div ha.size _)

private theorem maximum {a b : Reg} {i j w z : ℕ} (ha : a.Fits i w) (hb : b.Fits j z)
    (hz : z ≤ w) : (op max a b).Fits (i+j+1) w :=
  ha.bin hb le_rfl hz (sz_max ha.size (hb.size.trans hz))

private theorem empty_fits {n : ℕ} {a b : Unit → Reg} {i w : ℕ} (hn : n.size ≤ w)
    (hw : 1 ≤ w) (ha : (a ()).Fits i w) (hb : (b ()).Fits i w) :
    (ifEmpty n a b).Fits (3+i) w := by
  have hc := (read_fits (show (1 : ℕ).size ≤ w from hw)).sub (read_fits hn) le_rfl
  simp only [ifEmpty]
  split
  · exact ha.seq hc.visits hc.peak
  · exact hb.seq hc.visits hc.peak

private theorem fold_fits {α : Type} {f : α → Reg} {s : List α} {i w : ℕ}
    (hf : ∀ a ∈ s, (f a).Fits i w) :
    (foldReg f s).Fits (s.length * (i+1)+1) (w+s.length) := by
  induction s with
  | nil => simpa [foldReg] using read_fits (show (0:ℕ).size ≤ w from Nat.zero_le _)
  | cons a s ih =>
    have ht := ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))
    have hv := (hf a List.mem_cons_self).add ht (Nat.le_add_right _ _)
    rw [foldReg, List.length_cons, Nat.succ_mul]
    exact hv.mono (by omega) (by omega)

theorem factorR_fits : p.factorR.Fits 3 p.width := by
  have h := p.w100
  exact maximum (read_fits (show (1:ℕ).size ≤ p.width by rw [Nat.size_one]; omega))
    (read_fits ((sz_nat _).trans (p.card_le p.L))) le_rfl

theorem baseR_fits : p.baseR.Fits 3 p.width := by
  have h := (read_fits (le_refl p.d.size)).mul (read_fits (le_refl p.q.den.size))
  exact h.mono le_rfl (by unfold width; omega)

theorem denR_fits : p.denR.Fits 7 (2*p.width) := by
  rw [two_mul]
  exact p.baseR_fits.mul p.factorR_fits

theorem unitR_fits (k : ℕ) (hk : k ≤ 2*p.x.n) :
    (p.unitR k).Fits (10*(k+1)) (p.room k) := by
  induction k with
  | zero =>
    rw [unitR, room, zero_add, one_mul]
    exact p.denR_fits.mono (by decide) (by omega)
  | succ k ih =>
    have hv := ((read_fits (sz_nat (k+1))).mul p.denR_fits).mul (ih (by omega))
    rw [unitR]
    apply hv.mono (by omega)
    rw [room, room, Nat.succ_mul (k+1)]
    have := p.n_le
    omega

theorem termR_fits (u v w : ℕ) (hu : u.size ≤ w) (hv : v.size ≤ w) (hw : p.width ≤ w)
    (i : Fin p.x.n) (a : Atom) (ha : a ∈ p.x.row i) :
    (p.termR u v a).Fits 15 (w + 3*p.width) := by
  have hs := (p.x.atom_bits_le i a ha).trans p.bits_le
  unfold Atom.bits RatPair.bits wordBits at hs
  have hp := (read_fits (show a.prob.num.size ≤ p.width by omega)).mul
    (divide p.baseR_fits (read_fits (show a.prob.den.size ≤ p.width by omega)) le_rfl)
  have hm := (read_fits (show a.mark.num.size ≤ p.width by omega)).mul
    (divide (read_fits hu) (read_fits (show a.mark.den.size ≤ p.width by omega)) hw)
  exact (hp.mul (maximum hm (read_fits hv) (by omega))).mono (by decide) (by omega)

theorem integralR_fits (u v w : ℕ) (hu : u.size ≤ w) (hv : v.size ≤ w)
    (hw : p.width ≤ w) (i : Fin p.x.n) :
    (p.integralR u v i).Fits (p.width*16+1) (w + 4*p.width) := by
  have := (p.x.row_length_le_bits i).trans p.bits_le
  exact (fold_fits (p.termR_fits u v w hu hv hw i)).mono (by omega) (by omega)

/-- Two linear loops, over the labels and the atoms of each law. -/
def sumVisits := p.width*(p.width*16+2)+1

private theorem fold_indices {f : Fin p.x.n → Reg} {w : ℕ} (C : Key p.x.n)
    (hf : ∀ i, (f i).Fits (p.width*16+1) (w+4*p.width)) :
    (foldReg f (indices C)).Fits p.sumVisits (w+5*p.width) := by
  have hc : (indices C).length ≤ p.width := by
    apply (List.length_filter_le _ _).trans
    simpa using p.n_le
  exact (fold_fits (s := indices C) (fun i _ => hf i)).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _) (by omega)

theorem namedR_fits {t : Table} {w u : ℕ} (ht : Fits t w) (hu : u.size ≤ w)
    (hw : p.width ≤ w) (C : Key p.x.n) (l : ℕ) :
    (p.namedR t u C l).Fits (p.sumVisits+4) (w+6*p.width) := by
  have hs := p.fold_indices C fun i =>
    p.integralR_fits u _ w hu (p.child_size ht (C.erase i) l) hw i
  exact (p.factorR_fits.mul hs).mono (by omega) (by omega)

theorem lightR_fits (u v w : ℕ) (hu : u.size ≤ w) (hv : v.size ≤ w) (hw : p.width ≤ w) :
    (p.lightR u v).Fits (3+(p.sumVisits+9)) (w+5*p.width) := by
  have := p.w100
  apply empty_fits ((sz_nat _).trans ((p.card_le p.L).trans (by omega))) (by omega)
  · exact (p.denR_fits.mul (read_fits hv)).mono (by omega) (by omega)
  · exact (p.fold_indices p.L (p.integralR_fits u v w hu hv hw)).mono (by omega) le_rfl

theorem anonR_fits {t : Table} {w u : ℕ} (ht : Fits t w) (hu : u.size ≤ w)
    (hw : p.width ≤ w) (C : Key p.x.n) (l : ℕ) (hl : l ≤ p.x.n) :
    (p.anonR t u C l).Fits (3+(p.sumVisits+17)) (w + 6*p.width) := by
  have hs := (sz_nat l).trans (hl.trans p.n_le)
  have := p.w100
  have hj := (read_fits hs).sub (read_fits (sz_nat 1)) (by omega)
  apply empty_fits (hs.trans (by omega)) (by omega)
  · exact (read_fits (sz_nat 0)).mono (by omega) (by omega)
  · have hm := (read_fits hs).mul
      (p.lightR_fits u _ w hu (p.child_size ht C (l-1)) hw)
    exact (hm.seq hj.visits (hj.peak.trans (Nat.succ_le_succ (Nat.le_add_right _ _)))).mono
      (by omega) (by omega)

/-- A measured numerator includes the computation of the child unit. -/
theorem numeratorR_fits (t : Table) (k : ℕ) (hk : k ≤ 2*p.x.n)
    (ht : ∀ j, k = j+1 → Fits t (p.room j))
    (C : Key p.x.n) (l : ℕ) (hl : l ≤ p.x.n) :
    (p.numeratorR t C l k).Fits (10*k + 2*p.sumVisits + 25) (p.room k) := by
  have := p.w100
  cases k with
  | zero =>
    have hn : p.q.num.size ≤ p.width := by unfold width; omega
    have hd : p.q.den.size ≤ p.width := by unfold width; omega
    rw [numeratorR, room, zero_add, one_mul]
    exact ((read_fits hn).mul (divide p.denR_fits (read_fits hd) (by omega))).mono
      (by omega) (by omega)
  | succ k =>
    have hu := p.unitR_fits k (by omega)
    have hw : p.width ≤ p.room k := by rw [room, Nat.succ_mul]; omega
    have hn := p.namedR_fits (ht k rfl) hu.size hw C l
    have ha := p.anonR_fits (ht k rfl) hu.size hw C l hl
    have hs := hn.add ha le_rfl
    rw [numeratorR]
    apply (hs.seq hu.visits (hu.peak.trans (by omega))).mono (by omega)
    rw [room, room, Nat.succ_mul (k+1)]
    omega

/-- Every arithmetic instruction contributing to a cell is in the sequenced
bill. Intermediate operands are covered by the peak bound as well. -/
theorem emit_fits (t : Table) (k : ℕ) (hk : k ≤ 2*p.x.n)
    (ht : ∀ j, k = j+1 → Fits t (p.room j))
    (s : List (Fin p.x.n)) (hs : s ∈ p.keys) (hl : k-s.length ≤ p.x.n) :
    (p.emit t k s).2.visits ≤ p.width^4 ∧ (p.emit t k s).2.peak ≤ p.width^4 := by
  have h₁ := p.w100
  have h₂ := p.n_le
  have hlen := p.card_le s.toFinset
  rw [List.toFinset_card_of_nodup (p.key_ok hs).1] at hlen
  have hw : 2*p.width ≤ p.room k := by rw [room, Nat.succ_mul k]; omega
  have hj := (read_fits ((sz_nat k).trans (show k ≤ p.room k by omega))).sub
    (read_fits (sz_nat s.length)) (by omega)
  have hn := p.numeratorR_fits t k hk ht s.toFinset _ hl
  have hd := p.unitR_fits k hk
  have he := p.room_fits hk
  constructor
  · apply (Nat.add_le_add (Nat.add_le_add hj.visits hn.visits) hd.visits).trans
    unfold sumVisits
    have h : 100 ≤ p.width^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (p.width^2) h]
  · exact max_le (max_le (hj.peak.trans he) (hn.peak.trans he)) (hd.peak.trans he)

theorem generate_fits (t : Table) (k : ℕ) (hk : k ≤ 2*p.x.n)
    (ht : ∀ j, k = j+1 → Fits t (p.room j))
    (ss : List (List (Fin p.x.n))) (hs : ∀ s ∈ ss, s ∈ p.keys ∧ k-s.length ≤ p.x.n) :
    (p.generate t k ss).bill.visits ≤ ss.length * p.width^4 ∧
      (p.generate t k ss).bill.peak ≤ p.width^4 := by
  induction ss with
  | nil =>
    exact ⟨Nat.zero_le _, one_le_pow₀ (by have := p.w100; omega)⟩
  | cons s ss ih =>
    obtain ⟨h₁,h₂⟩ := hs s List.mem_cons_self
    obtain ⟨hv,hp⟩ := p.emit_fits t k hk ht s h₁ h₂
    obtain ⟨hvs,hps⟩ := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, Nat.succ_mul, add_comm]
    exact ⟨Nat.add_le_add hv hvs, max_le hp hps⟩

theorem layerR_fits (t : Table) (k : ℕ) (hk : k ≤ 2*p.x.n)
    (ht : ∀ j, k = j+1 → Fits t (p.room j)) :
    (p.layerR t k).bill.visits ≤ p.keys.length * p.width^4 ∧
      (p.layerR t k).bill.peak ≤ p.width^4 := by
  unfold layerR
  have hf := p.generate_fits t k hk ht
    (p.keys.filter fun s => decide (s.length ≤ k ∧ k - s.length ≤ p.x.n)) (by
      intro s hs
      obtain ⟨ha, hb⟩ := List.mem_filter.mp hs
      exact ⟨ha, (of_decide_eq_true hb).2⟩)
  exact ⟨hf.1.trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _)), hf.2⟩

/-- The structural charge uses the actual key and old-table lengths. The
extra slots cover generation and finalization for empty lists. -/
theorem traversal_cost (hf : p.flags.Nodup) (hr : ∀ i ∈ p.flags, i < p.x.n)
    (t : Table) (hb : t.length + 1 ≤ p.scaleArg^3) :
    (p.structureBill t).charge ≤ (p.keys.length+1)*p.scaleArg^22 := by
  calc
    _ ≤ (p.keys.length+1) * p.scaleArg^3 * p.scaleArg^3 * p.scaleArg^8 *
        (p.scaleArg^4)^2 :=
      Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) hb) (p.flag_bits hf hr))
          (Nat.pow_le_pow_left p.width_le _))
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left p.width_le _) _)
    _ = _ := by ring

/-- A pass charges both traversal and arithmetic. For an arbitrary supplied
table its operands must fit the previous depth's bit allowance. -/
theorem pass_cost (hf : p.flags.Nodup) (hr : ∀ i ∈ p.flags, i < p.x.n)
    (b : Built) (k : ℕ) (hb : b.table.length + 1 ≤ p.scaleArg^3)
    (hk : k ≤ 2*p.x.n) (ht : ∀ j, k = j+1 → Fits b.table (p.room j)) :
    (p.pass b k).bill.charge ≤ b.bill.charge + p.scaleArg^23 := by
  obtain ⟨hv,hp⟩ := p.layerR_fits b.table k hk ht
  have he : (p.layerR b.table k).bill.charge ≤ p.scaleArg^22 := by
    apply (p.layerR b.table k).bill.priced.trans
    have hw := p.scale_lb
    calc
      _ ≤ p.scaleArg * p.scaleArg^4 * (p.scaleArg^4)^2 :=
        Nat.mul_le_mul (hv.trans (Nat.mul_le_mul ((Nat.le_succ _).trans p.count_le)
          (Nat.pow_le_pow_left p.width_le _)))
          (Nat.pow_le_pow_left (hp.trans (Nat.pow_le_pow_left p.width_le _)) _)
      _ = p.scaleArg^13 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  apply Nat.add_le_add_left
  apply (Nat.add_le_add (p.traversal_cost hf hr b.table hb) he).trans
  rw [← Nat.succ_mul, pow_succ' _ 22]
  have hs : p.keys.length + 1 + 1 ≤ p.scaleArg := by
    have := p.keys_le
    unfold scaleArg
    omega
  exact Nat.mul_le_mul_right _ hs

theorem run_cost (hf : p.flags.Nodup) (hr : ∀ i ∈ p.flags, i < p.x.n)
    (k : ℕ) (hk : k ≤ 2*p.x.n) : (p.run k).bill.charge ≤ (k+1)*p.scaleArg^23 := by
  induction k with
  | zero =>
    have h := p.pass_cost hf hr ⟨[], batch 0 1⟩ 0
      (show 1 ≤ p.scaleArg^3 from one_le_pow₀ (by have := p.scale_lb; omega)) hk (by intros; omega)
    simpa [run, batch] using h
  | succ k ih =>
    have hl : k ≤ 2*p.x.n := by omega
    rw [run, Nat.succ_mul (k+1)]
    have ht : ∀ j, k+1 = j+1 → Fits (p.run k).table (p.room j) := by
      intro j hj
      rw [show j = k by omega]
      exact p.run_fits k hl
    exact (p.pass_cost hf hr _ _ (p.length_le hl) hk ht).trans
      (Nat.add_le_add_right (ih hl) _)

/-- Visit count of a rectangular pass before rounding up to the fixed block in
`pass`. Lists and finite sets are traversed sequentially. For each subset,
allowing an extra iteration for termination, the rectangles are as follows.

* At most k+1 denominator steps including the terminal price. Each step has
  room to form the label complement by n flag scans and two nested label
  loops, to multiply the unit, and to repeat for the child denominator.
* At most n named children and one anonymous child need table scans. Each
  old row gets two nested label loops for removing duplicates and testing
  both inclusions, plus a slot comparison and copying the numerator.
* At most n named and n light integrals. Each allows n row skips followed
  by at most the input length in atoms. The 64 visits per slot cover
  access to all four fields, label tests, dispatch and loop control.
  The divisions, products, maximum and sum are billed separately.
* The last rectangle covers subset enumeration (each flatMap replaces
  a key by two cons cells per level), key erasure, depth tests, combining
  the two sums, writing the key and pair and appending the new layer.

The prior table is shared read-only. Sizes used for instrumentation do
not form part of the simulated data. -/
def passSteps (t : Table) (k : ℕ) :=
  let n := p.x.n + 1
  let r := p.x.bits + 1
  let f := listBits wordBits p.flags + 1
  let rows := t.length + 1
  (p.keys.length + 1) *
    (128*n^2*f*(k+1) + 2*n*(64*n^2*rows + 64*n*r) + 64*n^2)

/-- The charged block includes all the rectangles, even at depth zero. -/
theorem pass_steps_le (k : ℕ) (t : Table) (hk : k ≤ 2*p.x.n) :
    p.passSteps t k ≤ (p.keys.length + 1) * (t.length + 1) *
      (listBits wordBits p.flags + 1) * p.width^8 := by
  let w := p.width
  let f := listBits wordBits p.flags + 1
  let rows := t.length + 1
  have hw : 100 ≤ w := p.w100
  have hr : p.x.bits+1 ≤ w := by unfold w width; omega
  have hn : p.x.n+1 ≤ w := by have := p.x.n_le_bits; omega
  have hj : k+1 ≤ 2*w := by omega
  have h₁ : 1 ≤ rows := Nat.succ_pos _
  have h₂ : 1 ≤ f := Nat.succ_pos _
  have h₃ : 1 ≤ w := by omega
  simp only [passSteps, mul_assoc (p.keys.length + 1)]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 128*w^2*f*(2*w) + 2*w*(64*w^2*rows + 64*w*w) + 64*w^2 := by gcongr
    _ ≤ 128*w^2*f*(2*w)*rows + 2*w*(64*w^2*rows*f + 64*w*w*rows*f) +
        64*w^2*w*rows*f := by
      apply Nat.add_le_add
      · apply Nat.add_le_add (Nat.le_mul_of_pos_right _ h₁)
        apply Nat.mul_le_mul_left
        exact Nat.add_le_add (Nat.le_mul_of_pos_right _ h₂)
          ((Nat.le_mul_of_pos_right _ h₁).trans (Nat.le_mul_of_pos_right _ h₂))
      · exact ((Nat.le_mul_of_pos_right _ h₃).trans
          (Nat.le_mul_of_pos_right _ h₁)).trans (Nat.le_mul_of_pos_right _ h₂)
    _ = rows * (f * (576*w^3)) := by ring
    _ ≤ rows * (f * w^8) := by
      have h : 576 ≤ w^5 :=
        (show 576 ≤ 100^5 by decide).trans (Nat.pow_le_pow_left hw _)
      rw [show (8 : ℕ) = 5+3 by decide, pow_add]
      gcongr
    _ = _ := (mul_assoc rows f (w^8)).symm

/-- Structural reads and the sequenced arithmetic bill on one actual pass.
The two list lengths used only to compute the charge are accounting fields.
The traversal itself needs label, key-length, depth and slot counters up to
twice the number of labels, plus the terminating step. -/
structure PassAudit (b : Built) (k : ℕ) : Prop where
  flags : p.flags.length ≤ p.x.n ∧ ∀ i ∈ p.flags, i < p.x.n
  keys : ∀ s ∈ p.keys, s.length ≤ p.x.n
  rows : ∀ i, (p.x.row i).length ≤ p.x.bits
  reads : ∀ i a, a ∈ p.x.row i → a.bits ≤ p.width^4
  counters : ∀ j ≤ 2*p.x.n+1, j.size + 1 ≤ p.width^4
  old : ∀ a ∈ b.table, p.Bounded a ∧ a.value.num.size + 1 ≤ p.width^4 ∧
    a.value.den.size + 1 ≤ p.width^4
  traversal : p.passSteps b.table k ≤ (p.structureBill b.table).visits
  visits : (p.layerR b.table k).bill.visits ≤ p.keys.length * p.width^4
  peak : (p.layerR b.table k).bill.peak ≤ p.width^4
  billed : (p.pass b k).bill.charge = b.bill.charge +
    ((p.structureBill b.table).charge + (p.layerR b.table k).bill.charge)
  paid : b.bill.charge + (p.passSteps b.table k * (p.width^4)^2 +
    (p.layerR b.table k).bill.charge) ≤ (p.pass b k).bill.charge

/-- The structural block pays for the indicated traversals in addition to
every arithmetic charge, and each read fits its allotted word. -/
theorem pass_audit (hf : p.flags.Nodup) (hr : ∀ i ∈ p.flags, i < p.x.n)
    (b : Built) (k : ℕ) (hk : k ≤ 2*p.x.n)
    (ht : ∀ j, k = j+1 → Fits b.table (p.room j))
    (ho : ∀ a ∈ b.table, p.Bounded a) (h0 : k = 0 → b.table = []) :
    p.PassAudit b k := by
  have hl : p.flags.length ≤ p.x.n := by
    rw [← List.toFinset_card_of_nodup hf, ← card_range p.x.n]
    exact card_le_card fun i hi => mem_range.mpr (hr i (List.mem_toFinset.mp hi))
  have hw := p.w100
  have he := p.room_fits (k := 0) (Nat.zero_le _)
  rw [room, zero_add, one_mul] at he
  obtain ⟨hv,hp⟩ := p.layerR_fits b.table k hk ht
  have hs := p.pass_steps_le k b.table hk
  refine ⟨⟨hl,hr⟩, ?_, p.x.row_length_le_bits, ?_, ?_, ?_, hs, hv, hp, rfl, ?_⟩
  · intro s hm
    rw [← List.toFinset_card_of_nodup (p.key_ok hm).1]
    simpa using s.toFinset.card_le_univ
  · intro i a ha
    exact ((p.x.atom_bits_le i a ha).trans p.bits_le).trans (by omega)
  · intro j hj
    have := p.n_le
    have := sz_nat j
    omega
  · intro a ha
    refine ⟨ho a ha, ?_⟩
    cases k with
    | zero => simp [h0 rfl] at ha
    | succ j =>
      obtain ⟨hn,hd⟩ := ht j rfl a ha
      have := p.room_fits (k := j) (by omega)
      omega
  · exact Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _) _

/-- Input to the pass at depth k. -/
def prior : ℕ → Built
  | 0 => ⟨[], batch 0 1⟩
  | k+1 => p.run k

/-- All predecessor bounds in the single-pass audit hold on the execution
itself. This includes the empty initial table. -/
theorem run_audit (hf : p.flags.Nodup) (hr : ∀ i ∈ p.flags, i < p.x.n)
    (k : ℕ) (hk : k ≤ 2*p.x.n) :
    p.run k = p.pass (p.prior k) k ∧ p.PassAudit (p.prior k) k := by
  refine ⟨by cases k <;> rfl, p.pass_audit hf hr _ _ hk ?_ ?_ ?_⟩
  · intro j hj
    subst k
    exact p.run_fits j (by omega)
  · intro a ha
    cases k with
    | zero => simp [prior] at ha
    | succ j => exact p.run_bounded j a ha
  · intro he
    subst k
    rfl

end Size
end DP

/-- The framed size alone, for subsequent sequential access to the table. -/
theorem buildTable_bits (x : ListedInput) (flags : List ℕ) (d : ℕ) (q : RatPair) :
    listBits Cell.bits (buildTable x flags d q).table ≤
      (x.bits + d.size + q.num.size + q.den.size + 2^flags.length + 100)^7 :=
  (DP.mk x flags d q).table_bits le_rfl

/-- Total charge for building and recording the table, including the full
serialized size. The polynomial degree is independent of the designation. -/
theorem buildTable_cost (x : ListedInput) (flags : List ℕ) (d : ℕ) (q : RatPair)
    (hf : flags.Nodup) (hr : ∀ i ∈ flags, i < x.n) :
    let r := buildTable x flags d q
    r.bill.charge + listBits Cell.bits r.table ≤
      (x.bits + d.size + q.num.size + q.den.size + 2^flags.length + 100)^40 := by
  let p := DP.mk x flags d q
  have hc := p.run_cost hf hr (2*p.x.n) le_rfl
  have hw := p.scale_lb
  have hm : 1 ≤ p.scaleArg := by omega
  apply (Nat.add_le_add hc (p.table_bits le_rfl)).trans
  change _ ≤ p.scaleArg^40
  calc
    _ ≤ p.scaleArg^2 * p.scaleArg^23 + p.scaleArg^25 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (p.pass_count le_rfl))
        (Nat.pow_le_pow_right hm (by decide))
    _ ≤ p.scaleArg^26 := by
      rw [← pow_add, show 2+23 = 25 by decide, ← mul_two, pow_succ _ 25]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := Nat.pow_le_pow_right hm (by decide)

end ProphetSeparation.EPTAS
