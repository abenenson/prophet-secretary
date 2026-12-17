module

public import ProphetSeparation.EPTAS.Assembly
public import ProphetSeparation.EPTAS.Prepare
public import ProphetSeparation.EPTAS.Bellman
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The uniform-flag approximation algorithm

On framed binary input the compiler reads all bits, computes the prophet
scale and the grid parameters, and tests for zero scale. Otherwise it builds
the Bellman table and reads its root to compute the endpoints. Both branches
serialize the entire output. A policy uses the read-only table, rank and
designated arrival flags.

In this model, arithmetic is charged per instrumented operation at actual
operand widths; structural traversal is charged by itemized step counts,
audited against the loops, not derived automatically.
The kernel checks the arithmetic and proves that the structural allowances
cover the stated counts. These include key preparation and sequential lookup.

The preprocessing and output length bound uses the charged word model.
Its parameter factor is doubly exponential in the accuracy parameter k.
It makes no claim about a simulation on a particular machine or the speed
of the Lean evaluator.
-/

@[expose] public section
namespace ProphetSeparation.EPTAS

def Result.prepend (r : Result) (cost : Bill) : Result := ⟨r.out, cost.seq r.bill⟩

/-- Read the scale numerator and compare it to zero. -/
def scaleTest (n : ℕ) : Reg :=
  op (fun a b => if a = b then 0 else 1) (readNat n) (readNat 0)

theorem scaleTest_zero (n : ℕ) : (scaleTest n).val = 0 ↔ n = 0 := by
  by_cases h : n = 0 <;> simp [scaleTest, h]

theorem scaleTest_fits (n : ℕ) : (scaleTest n).Fits 3 (n.size + 1) := by
  apply (Measured.read_fits (le_refl n.size)).bin
    (Measured.read_fits (le_refl (Nat.size 0))) (Nat.le_succ _) (Nat.zero_le _)
  change (if n = 0 then 0 else 1 : ℕ).size ≤ n.size + 1
  split
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ (Nat.zero_le n.size)

def compile (x : ListedInput) : Result :=
  let z := prepare x
  let test := scaleTest z.m.num
  let start := (x.read.seq z.bill).seq test.bill
  if test.val = 0 then emit zeroOutput start else
    let dp := buildTable x z.flags z.d z.q.pair
    (assemble x z.flags z.b z.m.pair z.t.pair dp.table).prepend (start.seq dp.bill)

variable {x : ListedInput}

private theorem active (h : x.Valid) (hz : (prepare x).m.num ≠ 0) :
    0 < prophet (x.I h) := by
  rw [← prepare_scale h, Fraction.real]
  exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast (prepare_pos h).1)

private theorem flags_range (h : x.Valid) (hp : 0 < prophet (x.I h)) :
    ∀ i ∈ (prepare x).flags, i < x.n := by
  obtain ⟨_,_,_,_,_,hf⟩ := prepare_spec h hp
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hf ▸ List.mem_toFinset.mpr hi)
  exact j.isLt

/-- All computations producing the flag rule and endpoints are executable.
The semantic claim concerns the policies of the given finite instance. -/
theorem compile_spec (x : ListedInput) (h : x.Valid) :
    Solves x h (compile x).out := by
  by_cases hz : (prepare x).m.num = 0
  · have hm : prophet (x.I h) = 0 := by
      rw [← prepare_scale h, Fraction.real, hz, Nat.cast_zero, zero_div]
    simp only [compile, scaleTest_zero, ite_eq_left hz, emit]
    exact zero_solves h hm
  have hp := active h hz
  obtain ⟨hM,hQ,hT⟩ := prepare_pos h
  obtain ⟨hd,ha⟩ := prepare_d h
  obtain ⟨hs,hq,ht,hb,hn,hf⟩ := prepare_spec h hp
  let z := prepare x
  obtain ⟨hc,hcov,hval⟩ := buildTable_spec x z.flags z.d z.q.pair h hd ha hQ
  simp only [compile, scaleTest_zero, ite_eq_right hz, Result.prepend]
  exact assemble_spec (q := z.q.pair) h (prepare_scale h) hp hM hT hs hq ht hb hn
    (flags_range h hp) hf hc hcov hval

section Cost

private theorem bounds {L J s d q₁ q₂ : ℕ} (hd : d ≤ L)
    (h₁ : q₁ ≤ (L + J + 100)^2) (h₂ : q₂ ≤ (L + J + 100)^2) :
    let u := budgetBase L J s
    L + d + q₁ + q₂ + 2^s + 100 ≤ u^2 ∧ 4*(L + J + 100)^2 + 2 ≤ u^14 := by
  let a := L + J + 2^s + 100
  have ha : 100 ≤ a := Nat.le_add_left _ _
  have h3 : L + J + 100 ≤ a := Nat.add_le_add_right (Nat.le_add_right _ _) 100
  have h4 := Nat.pow_le_pow_left h3 2
  have h5 : a ≤ a^2 := Nat.le_self_pow (by decide) _
  have h6 : L + 2^s + 100 ≤ a := by unfold a; omega
  change L + d + q₁ + q₂ + 2^s + 100 ≤ (5*a)^2 ∧ _ ≤ (5*a)^14
  have h7 : (5*a)^2 = 25*a^2 := by ring
  constructor
  · omega
  · exact le_trans (by omega : 4*(L + J + 100)^2 + 2 ≤ (5*a)^2)
      (Nat.pow_le_pow_right (by omega) (by decide))

private theorem flag_budget (h : x.Valid) (hp : 0 < prophet (x.I h)) :
    (prepare x).flags.length ≤ flagLimit x.k := by
  obtain ⟨hs,hq,_,_,hn,hf⟩ := prepare_spec h hp
  have he := labels_eq hf
  have hb := flag_limit h hp hs
  rw [← hq] at hb
  rw [← labels_card hn (flags_range h hp), he]
  exact hb

private theorem cost_at (h : x.Valid) {s : ℕ} (hs : (prepare x).m.num ≠ 0 →
      (prepare x).flags.length = s)
    (hc : (prepare x).bill.charge ≤ (x.bits + levels (x.eps/100) + 100)^30)
    (hb : (prepare x).b.size ≤ (x.bits + levels (x.eps/100) + 100)^30) :
    let u := budgetBase x.bits (levels (x.eps/100)) s
    (compile x).bill.charge + (compile x).out.bits ≤ 1000000*u^84 := by
  intro u
  let z := prepare x
  let L := x.bits + levels (x.eps/100) + 100
  have hu : 100 ≤ u := by
    unfold u budgetBase
    have : 100 ≤ x.bits + levels (x.eps/100) + 2^s + 100 := Nat.le_add_left _ _
    omega
  have hL : L ≤ u := by
    have : L ≤ x.bits + levels (x.eps/100) + 2^s + 100 :=
      Nat.add_le_add_right (Nat.le_add_right _ _) 100
    unfold u budgetBase; omega
  have hx : x.bits ≤ u := (show x.bits ≤ L by unfold L; omega).trans hL
  have hp : 0 < u := by omega
  have h30 : L^30 ≤ u^30 := Nat.pow_le_pow_left hL _
  have h84 : u^30 ≤ u^84 := Nat.pow_le_pow_right hp (by decide)
  have hread : x.read.charge ≤ u^84 := by
    rw [ListedInput.read_charge]
    exact hx.trans (Nat.le_self_pow (by decide) _)
  have hpre : z.bill.charge ≤ u^84 := hc.trans (h30.trans h84)
  obtain ⟨hd,hm₁,hm₂,hq₁,hq₂,ht₁,ht₂⟩ := prepare_width h
  obtain ⟨harg,hpair⟩ := bounds (s := s) hd hq₁ hq₂
  have htest : (scaleTest z.m.num).bill.charge ≤ 3*u^84 := by
    have hm : z.m.num.size + 1 + 1 ≤ u^14 := by
      change z.m.num.size ≤ L^2 at hm₁
      change 4*L^2 + 2 ≤ u^14 at hpair
      omega
    have test := scaleTest_fits z.m.num
    refine (Bill.priced _).trans (Nat.mul_le_mul test.visits ?_)
    refine (Nat.pow_le_pow_left test.peak 2).trans ?_
    exact (Nat.pow_le_pow_left hm 2).trans (by
      rw [← pow_mul]; exact Nat.pow_le_pow_right hp (by decide))
  have h100 : 100 ≤ u^84 := hu.trans (Nat.le_self_pow (by decide) _)
  by_cases hz : z.m.num = 0
  · simp only [compile, scaleTest_zero, ite_eq_left (show (prepare x).m.num = 0 from hz), emit,
      Bill.seq, zeroOutput_bits]
    change x.read.charge + z.bill.charge + (scaleTest z.m.num).bill.charge + 16 + 16 ≤ _
    omega
  have hpos := active h hz
  have hn := (prepare_spec h hpos).2.2.2.2.1
  have hr := flags_range h hpos
  have hlen : z.flags.length ≤ x.n := by
    rw [← labels_card hn hr]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  let dp := buildTable x z.flags z.d z.q.pair
  have hdp : x.bits + z.d.size + z.q.pair.num.size + z.q.pair.den.size + 2^z.flags.length + 100
      ≤ u^2 := by rw [show z.flags.length = s from hs hz]; exact harg
  have hbits : listBits Cell.bits dp.table ≤ u^14 :=
    (buildTable_bits _ _ _ _).trans ((Nat.pow_le_pow_left hdp 7).trans_eq (pow_mul u 2 7).symm)
  have hcharge : dp.bill.charge ≤ u^84 := by
    have hd' := buildTable_cost x z.flags z.d z.q.pair hn hr
    refine (Nat.le_add_right _ _).trans (hd'.trans ((Nat.pow_le_pow_left hdp 40).trans ?_))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp (by decide)
  have hwidth (a : Fraction) (h₁ : a.num.size ≤ L^2) (h₂ : a.den.size ≤ L^2) :
      a.pair.bits ≤ u^14 := by
    change 4*L^2 + 2 ≤ u^14 at hpair
    change 2*a.num.size+1 + (2*a.den.size+1) ≤ _
    omega
  let r := assemble x z.flags z.b z.m.pair z.t.pair dp.table
  have hout : r.bill.charge + r.out.bits ≤ 100000*u^84 :=
    assemble_cost hu hx hlen hr (hb.trans h30) (hwidth _ hm₁ hm₂) (hwidth _ ht₁ ht₂) hbits
  simp only [compile, scaleTest_zero, ite_eq_right (show (prepare x).m.num ≠ 0 from hz), Result.prepend, Bill.seq]
  change x.read.charge + z.bill.charge + (scaleTest z.m.num).bill.charge +
    dp.bill.charge + r.bill.charge + r.out.bits ≤ _
  omega

end Cost

theorem compile_cost (x : ListedInput) (h : x.Valid) :
    (compile x).bill.charge + (compile x).out.bits ≤ parameterCost x.k * (x.bits+1)^degree := by
  obtain ⟨hc,_,_,_,_,_,_,_,_,hb,_,_⟩ := prepare_cost h
  by_cases hz : (prepare x).m.num = 0
  · exact (cost_at h (s := 0) (fun hn => (hn hz).elim) hc hb).trans
      (parameter_bound h (Nat.zero_le _))
  exact (cost_at h (s := (prepare x).flags.length) (fun _ => rfl) hc hb).trans
    (parameter_bound h (flag_budget h (active h hz)))

theorem eptas (x : ListedInput) (h : x.Valid) :
    Solves x h (compile x).out ∧
    (compile x).bill.charge + (compile x).out.bits ≤ parameterCost x.k * (x.bits+1)^degree :=
  ⟨compile_spec x h, compile_cost x h⟩

/-- The deterministic compiler returns a valid flag rule and a relative
bracket for the same-instance online optimum. The charge and the output
length have one fixed polynomial exponent in the binary input length. -/
theorem computed_eptas (x : ListedInput) (h : x.Valid) :
    let r := compile x
    let I := General.embed (x.I h)
    let opt := General.online I
    r.out.Valid x.n ∧ (r.out.K x.n).card ≤ flagLimit x.k ∧ General.Admissible (r.out.policy x.n) ∧
      (1-x.eps)*opt ≤ r.out.lo.real ∧ r.out.lo.real ≤ General.reward I (r.out.policy x.n) ∧
      opt ≤ r.out.hi.real ∧ r.out.hi.real - r.out.lo.real ≤ x.eps*opt ∧
      r.bill.charge + r.out.bits ≤ parameterCost x.k * (x.bits+1)^degree := by
  obtain ⟨⟨hv,hk,ha,hl,hr,hu,hw⟩,hc⟩ := eptas x h
  exact ⟨hv,hk,ha,hl,hr,hu,hw,hc⟩

end ProphetSeparation.EPTAS
