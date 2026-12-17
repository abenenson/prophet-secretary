module

public import ProphetSeparation.EPTAS.Performance
public import ProphetSeparation.EPTAS.Output
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Accuracy parameter and rational endpoints

The accuracy is part of the framed input. Only the ceiling of its reciprocal
enters the parameter factor. Endpoints use one common denominator, including
when the lower endpoint is clipped at zero.
-/

@[expose] public section
namespace ProphetSeparation.EPTAS

variable {x : ListedInput}

def flagLimit (k : ℕ) := 4 * (100*k)^(5+4000*k)

theorem k_eq (h : x.Valid) : x.k = ⌈1/x.eps⌉₊ := by
  have hnum : (0:ℝ) < x.acc.num := by exact_mod_cast h.acc_pos
  apply eq_of_forall_ge_iff
  intro t
  rw [ListedInput.k, ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul h.acc_pos,
    Nat.ceil_le, ListedInput.eps, RatPair.real, div_div_eq_mul_div, one_mul,
    div_le_iff₀ hnum, mul_comm]
  norm_cast

private theorem recip_le (h : x.Valid) : 1/(x.eps/100) ≤ 100*(x.k:ℝ) := by
  rw [k_eq h, div_div_eq_mul_div, one_mul, show 100 / x.eps = 100 * (1/x.eps) by ring]
  gcongr
  exact Nat.le_ceil _

theorem levels_le (h : x.Valid) : levels (x.eps/100) ≤ 400*x.k := by
  apply Nat.ceil_le.mpr
  push_cast
  rw [show 4 / (x.eps/100) = 4 * (1 / (x.eps/100)) by ring]
  linarith only [recip_le h]

theorem flag_limit (h : x.Valid) (hm : 0 < prophet (x.I h)) {j : ℕ}
    (hs : Success (x.I h) (x.eps/100) j) :
    (designated (x.I h) (x.eps/100) (price (x.eps/100) (prophet (x.I h)) j)).card ≤
      flagLimit x.k := by
  have hη : 0 < x.eps/100 := div_pos (x.eps_pos h) (by norm_num)
  have he := div_le_div_of_nonneg_right (x.eps_lt h).le (by norm_num : (0:ℝ) ≤ 100)
  have hb := flag_bound hη he hm hs
  have hz : 1 ≤ 100*(x.k:ℝ) :=
    le_trans (by linarith [Online.Scan.large hη he] : 1 ≤ 1/(x.eps/100)) (recip_le h)
  have he' : 5 + 10 * levels (x.eps/100) ≤ 5+4000*x.k := by have := levels_le h; omega
  rw [flagLimit, ← Nat.cast_le (α := ℝ)]
  push_cast
  exact hb.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) (recip_le h) _).trans (pow_le_pow_right₀ hz he'))
    (by norm_num))

structure Endpoints where
  lo : RatPair
  hi : RatPair
  bill : Bill

/-- Use the same charged arithmetic as the scale computation. Shared
registers are computed once, then each reuse pays a read. -/
def endpoints (acc m w : RatPair) : Endpoints :=
  let f := op (· * ·) (op (· * ·) (readNat 100) (readNat acc.den)) (readNat m.den)
  let c := op (· * ·) (readNat w.num) (readNat f.val)
  let e := op (· * ·) (op (· * ·) (readNat acc.num) (readNat m.num)) (readNat w.den)
  let d := op (· * ·) (readNat w.den) (readNat f.val)
  let lo := writePair
    (op (· - ·) (readNat c.val) (op (· * ·) (readNat 14) (readNat e.val))) (readNat d.val)
  let hi := writePair (op (· + ·) (readNat c.val) (readNat e.val)) (readNat d.val)
  let setup := ((f.bill.seq c.bill).seq e.bill).seq d.bill
  ⟨lo.pair, hi.pair, (setup.seq lo.bill).seq hi.bill⟩

variable {acc m w : RatPair}

theorem endpoints_pos (_ha : 0 < acc.den) (_hm : 0 < m.den) (_hw : 0 < w.den) :
    0 < (endpoints acc m w).lo.den ∧ 0 < (endpoints acc m w).hi.den := by
  exact ⟨write_pos _ _,write_pos _ _⟩

private theorem sub_clamp (a b : ℕ) :
    ((a-b : ℕ) : ℝ) = max 0 ((a:ℝ)-b) := by
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]

theorem endpoints_spec (ha : 0 < acc.den) (hm : 0 < m.den) (hw : 0 < w.den) :
    (endpoints acc m w).lo.real = max 0 (w.real - 14*(acc.real/100)*m.real) ∧
    (endpoints acc m w).hi.real = w.real + (acc.real/100)*m.real := by
  simp only [endpoints, Fraction.pair_real, write_real, op_val, read_val]
  simp only [RatPair.real, sub_clamp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · rw [← max_div_div_right (by positivity), zero_div]
    congr 1
    field_simp
  · field_simp

/-- Both endpoints together require at most 32 charged reads, arithmetic
operations, tests and writes. The width includes every intermediate. -/
theorem endpoints_fits (a m w : RatPair) :
    let r := endpoints a m w
    let u := a.bits + m.bits + w.bits + 16
    r.bill.visits ≤ 32 ∧ r.bill.peak ≤ u ∧ r.lo.bits + r.hi.bits ≤ 8*u + 4 := by
  intro r u
  let f := op (· * ·) (op (· * ·) (readNat 100) (readNat a.den)) (readNat m.den)
  let c := op (· * ·) (readNat w.num) (readNat f.val)
  let e := op (· * ·) (op (· * ·) (readNat a.num) (readNat m.num)) (readNat w.den)
  let d := op (· * ·) (readNat w.den) (readNat f.val)
  have read (k : ℕ) : (readNat k).Fits 1 k.size := Measured.read_fits le_rfl
  have hf : f.Fits 5 (7+a.den.size+m.den.size) :=
    ((Measured.read_fits (show Nat.size 100 ≤ 7 by decide)).mul (read _)).mul (read _)
  have hc : c.Fits 3 (w.num.size+(7+a.den.size+m.den.size)) :=
    (read _).mul (Measured.read_fits hf.size)
  have he : e.Fits 5 (a.num.size+m.num.size+w.den.size) := ((read _).mul (read _)).mul (read _)
  have hd : d.Fits 3 (w.den.size+(7+a.den.size+m.den.size)) :=
    (read _).mul (Measured.read_fits hf.size)
  let k := u-2
  have hk : 1 ≤ k := by unfold k u; omega
  have hu : k+2 = u := Nat.sub_add_cancel (by unfold u; omega)
  have hc' : c.val.size ≤ k := hc.size.trans (by unfold k u RatPair.bits wordBits; omega)
  have he' : 4+e.val.size ≤ k := by
    have := he.size
    unfold k u RatPair.bits wordBits
    omega
  have hd' : d.val.size ≤ k := hd.size.trans (by unfold k u RatPair.bits wordBits; omega)
  have hmargin := (Measured.read_fits (show Nat.size 14 ≤ 4 by decide)).mul (read e.val)
  have hlo := Measured.write_fits
    ((Measured.read_fits hc').sub hmargin he') (Measured.read_fits hd') hk
  have hhi := Measured.write_fits
    ((Measured.read_fits hc').add (Measured.read_fits (show e.val.size ≤ k by omega)) le_rfl)
    (Measured.read_fits (hd'.trans (Nat.le_succ k))) (by omega)
  refine ⟨?_,?_,?_⟩
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add hf.visits hc.visits) he.visits) hd.visits) hlo.visits) hhi.visits
  · refine max_le (max_le (max_le (max_le (max_le (hf.peak.trans ?_) (hc.peak.trans ?_))
      (he.peak.trans ?_)) (hd.peak.trans ?_)) (hlo.peak.trans (by omega))) (hhi.peak.trans_eq hu)
    all_goals unfold u RatPair.bits wordBits; omega
  · have h1 : r.lo.num.size ≤ k := hlo.num
    have h2 : r.lo.den.size ≤ k := hlo.den
    have h3 : r.hi.num.size ≤ k+1 := hhi.num
    have h4 : r.hi.den.size ≤ k+1 := hhi.den
    unfold RatPair.bits wordBits
    omega

theorem endpoints_cost (a m w : RatPair) :
    let r := endpoints a m w
    let u := a.bits + m.bits + w.bits + 16
    r.bill.charge ≤ 32*u^2 ∧ r.lo.bits + r.hi.bits ≤ 8*u + 4 := by
  obtain ⟨hv,hp,hb⟩ := endpoints_fits a m w
  exact ⟨(Bill.priced _).trans (Nat.mul_le_mul hv (Nat.pow_le_pow_left hp _)), hb⟩

/-- Absolute exponent on the framed input length. -/
def degree : ℕ := 84

/-- The parameter factor is explicit, no tightness claim. It bounds the
cost of a compiler operating in the charged word model. -/
def parameterCost (k : ℕ) : ℕ :=
  1000000 * (5*(400*k + 2^flagLimit k + 100))^degree

/-- Common bound before separating the accuracy and length variables. -/
def budgetBase (L J s : ℕ) := 5 * (L + J + 2^s + 100)

theorem parameter_bound (h : x.Valid) {s : ℕ} (hs : s ≤ flagLimit x.k) :
    1000000 * budgetBase x.bits (levels (x.eps/100)) s ^ degree ≤
      parameterCost x.k * (x.bits+1)^degree := by
  unfold parameterCost
  rw [mul_assoc 1000000, ← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h1 := levels_le h
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  unfold budgetBase
  rw [mul_assoc 5, mul_add _ x.bits 1, mul_one]
  have h3 : x.bits ≤ (400*x.k+2^flagLimit x.k+100)*x.bits := by
    exact Nat.le_mul_of_pos_left _ (by positivity)
  omega

end ProphetSeparation.EPTAS
