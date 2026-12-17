module

public import ProphetSeparation.EPTAS.Bracket
public import ProphetSeparation.EPTAS.Output
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decoding and writing the uniform flag table

The active branch reads the root from the same association list that the
policy uses. The key preparation block charges list membership and duplicate
removal and two length scans. A measured subtraction computes the slot.
Writing the terminated
lists and framed integers takes one visit for each emitted bit. The scale-zero
branch instead serializes a constant always-reject policy.
-/

@[expose] public section
namespace ProphetSeparation.EPTAS
open Finset

structure Result where
  out : Output
  bill : Bill

/-- The decoded rule reads only rank, the designated flags, the current
identity and its mark. -/
noncomputable def Output.policy (o : Output) (n : ℕ) : Policy n :=
  (o.rule (n := n) le_rfl).policy

def Solves (x : ListedInput) (h : x.Valid) (o : Output) : Prop :=
  let I := General.embed (x.I h)
  let opt := General.online I
  o.Valid x.n ∧ (o.K x.n).card ≤ flagLimit x.k ∧ General.Admissible (o.policy x.n) ∧
  (1-x.eps)*opt ≤ o.lo.real ∧ o.lo.real ≤ General.reward I (o.policy x.n) ∧
  opt ≤ o.hi.real ∧ o.hi.real - o.lo.real ≤ x.eps*opt

def emit (o : Output) (b : Bill) : Result := ⟨o, b.seq (batch o.bits 1)⟩

def assemble (x : ListedInput) (flags : List ℕ) (b : ℕ) (m t : RatPair) (table : Table) : Result :=
  let slot := op (· - ·) (readNat x.n) (readNat flags.length)
  let keyCost := (batch (8*(x.n+1)^2) (x.n.size+1)).seq slot.bill
  let root := chargedLookup table flags.toFinset slot.val x.n
  let e := endpoints x.acc m root.pair
  emit ⟨false,flags,b,t,e.lo,e.hi,table⟩ ((keyCost.seq root.bill).seq e.bill)

variable {n : ℕ} {x : ListedInput} {flags : List ℕ} {b : ℕ} {m t q : RatPair} {table : Table}

theorem labels_image (hr : ∀ i ∈ flags, i < n) :
    (labels n flags).image Fin.val = flags.toFinset := by
  ext i
  simp only [mem_image, labels, mem_filter, mem_univ, true_and, List.mem_toFinset]
  exact ⟨fun ⟨j,hj,he⟩ => he ▸ hj, fun hi => ⟨⟨i,hr i hi⟩,hi,rfl⟩⟩

theorem labels_eq {K : Key n} (hf : flags.toFinset = K.image Fin.val) :
    labels n flags = K := by
  ext i
  simp only [labels, mem_filter, mem_univ, true_and, ← List.mem_toFinset, hf, mem_image]
  exact ⟨fun ⟨j,hj,he⟩ => Fin.ext he ▸ hj, fun hi => ⟨i,hi,rfl⟩⟩

theorem labels_card (hn : flags.Nodup) (hr : ∀ i ∈ flags, i < n) :
    (labels n flags).card = flags.length := by
  rw [← card_image_of_injective _ Fin.val_injective, labels_image hr, List.toFinset_card_of_nodup hn]

theorem zero_solves (h : x.Valid) (hm : prophet (x.I h) = 0) : Solves x h zeroOutput := by
  have hp := zero_payoff (ε := x.eps) hm (zeroOutput.policy x.n)
  refine ⟨zeroOutput_valid _, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ l _ i v _
    simp [Output.policy, Flags.Rule.policy, Output.rule, zeroOutput]
  · exact (show zeroOutput.lo.real = 0 from zeroPair_real).symm ▸ hp.1
  · rw [show zeroOutput.lo.real = 0 from zeroPair_real]; exact hp.2.1
  · rw [show zeroOutput.hi.real = 0 from zeroPair_real]; exact hp.2.2.1
  · rw [show zeroOutput.hi.real = 0 from zeroPair_real,
      show zeroOutput.lo.real = 0 from zeroPair_real, sub_zero]
    exact hp.2.2.2

section Positive
open Online

/-- Coverage at all counts up to n gives equality of policies even on
histories inconsistent with a given flag pattern. -/
theorem decode_eq (o : Output) (r : Market n) (ha : o.reject = false)
    (ht : ∀ C ⊆ o.K n, ∀ l ≤ n, (lookup o.table (C.image Fin.val) l).real = r.W C l) :
    o.policy n = (r.rule (o.K n) le_rfl o.b o.t.real).policy := by
  funext history i v
  let C := (o.K n \ (o.K n \ remaining history)).erase i
  have hc : C ⊆ o.K n := (erase_subset _ _).trans sdiff_subset
  have hs := ht C hc (n-history.length-1-o.b-C.card) (by omega)
  simp only [Output.policy, Flags.Rule.policy, Output.rule, Market.rule, ha,
    Bool.false_eq_true, ↓reduceIte]
  rw [hs]

theorem lookup_root (r : Market n) (hn : flags.Nodup) (hr : ∀ i ∈ flags, i < n)
    (hl : r.L = (labels n flags)ᶜ)
    (ht : ∀ C ⊆ labels n flags, ∀ l ≤ n,
      (lookup table (C.image Fin.val) l).real = r.W C l) :
    (lookup table flags.toFinset (n-flags.length)).real = r.W (labels n flags) r.L.card := by
  have h := ht _ (Subset.refl _) r.L.card (by simpa using card_le_univ r.L)
  have hc : r.L.card = n - flags.length := by
    rw [hl, card_compl, Fintype.card_fin, labels_card hn hr]
  rw [labels_image hr] at h
  rw [← hc, h]

private theorem table_market (h : x.Valid) {j : ℕ}
    (hq : q.real = price (x.eps/100) (prophet (x.I h)) j)
    (hf : flags.toFinset = (designated (x.I h) (x.eps/100) q.real).image Fin.val) :
    (⟨x.I h, (labels x.n flags)ᶜ, q.real, by unfold RatPair.real; positivity⟩ : Market x.n) =
      gridMarket (x.I h) (x.eps/100) j (by have := x.eps_pos h; positivity) := by
  simp only [labels_eq hf, hq, gridMarket, compl_eq_univ_sdiff]

/-- Given the outputs of the finite scan and the Bellman pass, root lookup
and endpoint arithmetic produce a certified output policy and bracket. -/
theorem assemble_spec (h : x.Valid) {j : ℕ}
    (hm : m.real = prophet (x.I h)) (hp : 0 < prophet (x.I h))
    (hm' : 0 < m.den) (ht' : 0 < t.den)
    (hs : Success (x.I h) (x.eps/100) j)
    (hq : q.real = price (x.eps/100) (prophet (x.I h)) j)
    (ht : t.real = cutoff (x.I h) (x.eps/100) q.real)
    (hb : b = reserveSize x.n (x.eps/100) (cap (x.eps/100) j) q.real)
    (hn : flags.Nodup) (hr : ∀ i ∈ flags, i < x.n)
    (hf : flags.toFinset = (designated (x.I h) (x.eps/100) q.real).image Fin.val)
    (hc : ∀ a ∈ table, a.key.Nodup ∧ a.key ⊆ flags ∧ a.slots ≤ x.n ∧ 0 < a.value.den)
    (hcov : ∀ C ⊆ labels x.n flags, ∀ l ≤ x.n, Covers table (C.image Fin.val) l)
    (hval : let r : Market x.n :=
              ⟨x.I h, (labels x.n flags)ᶜ, q.real, by unfold RatPair.real; positivity⟩
            ∀ C ⊆ labels x.n flags, ∀ l ≤ x.n,
              (lookup table (C.image Fin.val) l).real = r.W C l) :
    Solves x h (assemble x flags b m t table).out := by
  let η := x.eps/100
  let r := gridMarket (x.I h) η j (by unfold η; have := x.eps_pos h; positivity)
  let K := designated (x.I h) η r.q
  let W := r.W K r.L.card
  let o := (assemble x flags b m t table).out
  have hk : labels x.n flags = K := by
    rw [labels_eq hf, hq]; rfl
  have hK : o.K x.n = K := hk
  have hl : r.L = (labels x.n flags)ᶜ := by rw [hk, compl_eq_univ_sdiff]; rfl
  dsimp only at hval
  rw [table_market h hq hf] at hval
  have hroot := lookup_root r hn hr hl hval
  rw [hk] at hroot
  have hw := lookup_pos table flags.toFinset (x.n-flags.length) fun a ha => (hc a ha).2.2.2
  have hd := h.acc_pos.trans h.acc_lt
  have hz := endpoints_pos hd hm' hw
  have ⟨hlo,hhi⟩ := endpoints_spec hd hm' hw
  rw [hroot, hm] at hlo hhi
  change o.lo.real = max 0 (W - 14*η*prophet (x.I h)) at hlo
  change o.hi.real = W + η*prophet (x.I h) at hhi
  have hb' : o.b = reserveSize x.n η (cap η j) r.q := hb.trans (by rw [hq]; rfl)
  have ht'' : o.t.real = cutoff (x.I h) η r.q := ht.trans (by rw [hq]; rfl)
  have hdec := decode_eq o r rfl hval
  rw [hK, hb', ht''] at hdec
  have hε : x.eps ∈ Set.Ioo (0:ℝ) 1 := ⟨x.eps_pos h, x.eps_lt h⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := computed_payoff hε hp hs
  change Solves x h o
  refine ⟨⟨ht',hz.1,hz.2,hn,hr,hc,fun _ => hcov⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK]; exact flag_limit h hp hs
  · rw [hdec]; exact r.legal le_rfl _ _
  · rw [hlo]; exact h₁.trans (le_max_right _ _)
  · rw [hlo,hdec]
    refine max_le ?_ h₂
    rw [Six.reward_embed]
    exact nonneg_play _ _ _ _ _
  · rw [hhi]; exact h₃
  · rw [hhi,hlo]
    exact (sub_le_sub_left (le_max_right _ _) _).trans h₄

end Positive

section Accounting

private theorem flags_bits (hf : flags.length ≤ n) (hr : ∀ i ∈ flags, i < n) :
    listBits wordBits flags ≤ n * (1+(2*n+1)) + 1 := by
  have hw (i) (hi : i ∈ flags) : wordBits i ≤ 2*n+1 := by
    have hs : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
    have := hr i hi
    unfold wordBits
    omega
  exact (listBits_le _ _ hw).trans (by gcongr)

theorem assemble_cost {u : ℕ} (hu : 100 ≤ u) (hx : x.bits ≤ u)
    (hf : flags.length ≤ x.n) (hr : ∀ i ∈ flags, i < x.n)
    (hb : b.size ≤ u^30) (hm : m.bits ≤ u^14) (ht : t.bits ≤ u^14)
    (hc : listBits Cell.bits table ≤ u^14) :
    let r := assemble x flags b m t table
    r.bill.charge + r.out.bits ≤ 100000*u^84 := by
  let B := u^14
  let V := u^84
  have h0 : 0 < u := by omega
  have h1 : u ≤ B := Nat.le_self_pow (by decide) u
  have h2 : B ≤ V := Nat.pow_le_pow_right h0 (by decide : 14 ≤ 84)
  have h3 : u^30 ≤ V := Nat.pow_le_pow_right h0 (by decide : 30 ≤ 84)
  have hn := x.n_le_bits.trans hx
  have hs : x.n.size ≤ x.n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hk : 8*(x.n+1)^2*(x.n.size+1)^2 ≤ 128*V := by
    have h4 : u^4 ≤ V := Nat.pow_le_pow_right h0 (by decide : 4 ≤ 84)
    calc
      _ ≤ 8*(2*u)^2*(2*u)^2 := by gcongr <;> omega
      _ = 128*u^4 := by ring
      _ ≤ _ := by gcongr
  let slot := op (· - ·) (readNat x.n) (readNat flags.length)
  have hslot : slot.bill.charge ≤ 12*V := by
    have hg : slot.Fits 3 x.n.size :=
      (Measured.read_fits le_rfl).sub (Measured.read_fits (Nat.size_le_size hf)) le_rfl
    have hh : u^2 ≤ V := Nat.pow_le_pow_right h0 (by decide : 2 ≤ 84)
    calc
      _ ≤ 3*(x.n.size+1)^2 := (Bill.priced _).trans
        (Nat.mul_le_mul hg.visits (Nat.pow_le_pow_left hg.peak _))
      _ ≤ 3*(2*u)^2 := by gcongr; omega
      _ = 12*u^2 := by ring
      _ ≤ _ := by gcongr
  let w := lookup table flags.toFinset (x.n-flags.length)
  have hw : w.bits ≤ B+4 := (lookup_bits _ _ _).trans (by omega)
  have he := endpoints_cost x.acc m w
  have hwidth : x.acc.bits + m.bits + w.bits + 16 ≤ 5*B := by
    have := x.acc_bits_le
    omega
  have hep : (endpoints x.acc m w).bill.charge ≤ 800*V := by
    refine he.1.trans ((Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hwidth 2)).trans ?_)
    have h28 : u^28 ≤ V := Nat.pow_le_pow_right h0 (by decide : 28 ≤ 84)
    exact (show 32*(5*B)^2 = 800*u^28 by unfold B; ring).le.trans (by gcongr)
  have hl : (chargedLookup table flags.toFinset (x.n-flags.length) x.n).bill.charge ≤ 729*V := by
    refine (chargedLookup_cost _ _ _ _).trans
      ((Nat.pow_le_pow_left (show listBits Cell.bits table + x.n + 10 ≤ 3*B by omega) 6).trans ?_)
    unfold B V
    exact le_of_eq (by ring)
  have hf' : listBits wordBits flags ≤ 5*V := by
    have hh : u^2 ≤ V := Nat.pow_le_pow_right h0 (by decide : 2 ≤ 84)
    refine (flags_bits hf hr).trans ?_
    calc
      _ ≤ u*(1+(2*u+1))+1 := by gcongr
      _ ≤ 5*u^2 := by nlinarith
      _ ≤ 5*V := by gcongr
  have hout : (assemble x flags b m t table).out.bits ≤ 100*V := by
    change 1 + listBits wordBits flags + (2*b.size+1) + t.bits +
      (endpoints x.acc m w).lo.bits + (endpoints x.acc m w).hi.bits +
      listBits Cell.bits table ≤ 100*V
    have := he.2
    omega
  let r := assemble x flags b m t table
  change 8*(x.n+1)^2*(x.n.size+1)^2 + slot.bill.charge +
      (chargedLookup table flags.toFinset (x.n-flags.length) x.n).bill.charge +
      (endpoints x.acc m w).bill.charge + r.out.bits*1^2 + r.out.bits ≤ 100000*V
  rw [one_pow, mul_one]
  change r.out.bits ≤ 100*V at hout
  omega

end Accounting

end ProphetSeparation.EPTAS
