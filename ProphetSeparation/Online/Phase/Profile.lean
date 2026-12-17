module

public import ProphetSeparation.Online.Phase.Record
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

namespace Phase

/-! At each positive height in the gain profile, store the last occupied
horizontal price bin. A zero code means this height was never reached. -/

namespace Profile

def occupied (f : ℝ → ℝ) (z B h : ℝ) (k m : ℕ) :=
  m = 0 ∨ ∃ x ∈ Set.Icc z B, m = ⌊x/h⌋₊+1 ∧ (k+1:ℝ)*h ≤ f x

open scoped Classical in
def last (f : ℝ → ℝ) (z B h : ℝ) (k G : ℕ) (hG : 0 < G) : Fin G :=
  ⟨Nat.findGreatest (occupied f z B h k) (G-1),
    lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)⟩

variable {f g : ℝ → ℝ} {z B h x : ℝ} {G K : ℕ}

private theorem from_last (hp : 0 < h) (hz : 0 ≤ z) (hx : x ∈ Set.Icc z B)
    (hG : 0 < G) (hB : ⌊B/h⌋₊+2 ≤ G)
    (ha : Antitone g) (hm : Monotone (fun y ↦ y+g y))
    (k : ℕ) (hc : (k+1:ℝ)*h ≤ f x) (he : last f z B h k G hG = last g z B h k G hG) :
    (k+1:ℝ)*h ≤ g x + h := by
  classical
  have hl : ⌊x/h⌋₊+1 ≤ (last g z B h k G hG).val := by
    rw [← he]
    have hu := Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hp.le)
    exact Nat.le_findGreatest (by omega) (Or.inr ⟨x,hx,rfl,hc⟩)
  have ho : occupied g z B h k (last g z B h k G hG).val :=
    Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)
  rcases ho with h0|⟨y,hy,hj,hk⟩
  · omega
  have hij : ⌊x/h⌋₊ ≤ ⌊y/h⌋₊ := by omega
  have hx' := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (x/h))
  have hy' := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (hz.trans hy.1) hp.le))
  rcases le_total x y with hxy|hyx
  · linarith only [hk,ha hxy,hp]
  · linarith only [hm hyx,hk,hx',hy',
      mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hij) hp.le]

theorem compare (hp : 0 < h) (hz : 0 ≤ z) (hx : x ∈ Set.Icc z B)
    (hG : 0 < G) (hB : ⌊B/h⌋₊+2 ≤ G) (hf : ⌊f z/h⌋₊ ≤ K)
    (ha : Antitone f) (hb : Antitone g) (hm : Monotone (fun y ↦ y+g y))
    (hn : 0 ≤ g x) (he : ∀ k : Fin K, last f z B h k G hG = last g z B h k G hG) :
    f x - g x ≤ 2*h := by
  have hu := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (f x/h))
  have hc := (Nat.floor_mono (div_le_div_of_nonneg_right (ha hx.1) hp.le)).trans hf
  cases hq : ⌊f x/h⌋₊ with
  | zero => rw [hq] at hu; push_cast at hu; linarith
  | succ k =>
    have ht : (k+1 : ℝ)*h ≤ f x := by
      apply (le_div_iff₀ hp).mp
      have hl := (Nat.le_floor_iff' (by omega : k+1 ≠ 0)).mp hq.ge
      push_cast at hl
      exact hl
    have ht' := from_last hp hz hx hG hB hb hm k ht (he ⟨k,by omega⟩)
    rw [hq] at hu
    push_cast at hu
    linarith

abbrev Row (L G d : ℕ) := Fin L → Fin (2*2^d) → Fin G
abbrev Name (L G : ℕ) := Option (Σ d : Fin (2*L), Row L G d)

/-- The sum of the initial quantized gains supplies the bucket. All prices
of the same level share its scale. -/
structure Grid (L G : ℕ) where
  z : Fin L → ℝ
  h : Fin L → ℝ
  B : ℝ
  hz : ∀ j, 0 ≤ z j
  hp : ∀ j, 0 < h j
  top : ∀ j, ⌊B / h j⌋₊ + 2 ≤ G
  size : 0 < G

variable {L : ℕ}
namespace Grid
variable (a : Grid L G)

def weight (f : ℝ → ℝ) : ℕ := ∑ j, ⌊f (a.z j) / a.h j⌋₊

def name (f : ℝ → ℝ) : Name L G :=
  if ha : 0 < a.weight f ∧ Nat.log 2 (a.weight f) < 2*L then
    some ⟨⟨_,ha.2⟩, fun j k ↦ last f (a.z j) a.B (a.h j) k G a.size⟩
  else none

def read (r : Name L G) (j : Fin L) (k : ℕ) : ℕ :=
  match r with
  | none => 0
  | some ⟨d,u⟩ => if hk : k < 2*2^d.val then u j ⟨k,hk⟩ else 0

theorem approx (hw : a.weight f < 2^(2*L)) (ha : Antitone f) (hb : Antitone g)
    (hm : Monotone (fun y ↦ y + g y)) (j : Fin L) (hx : x ∈ Set.Icc (a.z j) a.B)
    (hn : 0 ≤ g x) (he : a.name f = a.name g) :
    f x - g x ≤ 2*a.h j := by
  have hl : ⌊f (a.z j)/a.h j⌋₊ ≤ a.weight f :=
    single_le_sum (f := fun k ↦ ⌊f (a.z k)/a.h k⌋₊) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  by_cases h : 0 < a.weight f
  · have hd := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h.ne').mpr hw
    have hu : a.weight f ≤ 2*2^Nat.log 2 (a.weight f) := by
      rw [mul_comm,← pow_succ]
      exact (Nat.lt_pow_succ_log_self (by decide) _).le
    refine compare (a.hp j) (a.hz j) hx a.size (a.top j) (hl.trans hu) ha hb hm hn ?_
    have hg : 0 < a.weight g ∧ Nat.log 2 (a.weight g) < 2*L := by
      by_contra hc
      simp only [name,dite_eq_left (And.intro h hd),dite_eq_right hc] at he
      contradiction
    have eqd : Nat.log 2 (a.weight f) = Nat.log 2 (a.weight g) := by
      simpa only [name,dite_eq_left (And.intro h hd),dite_eq_left hg,Option.map_some,
        Option.some.injEq] using congrArg (Option.map fun t ↦ t.fst.val) he
    intro k
    have hk : k.val < 2*2^Nat.log 2 (a.weight g) := eqd ▸ k.isLt
    apply Fin.ext
    simpa only [name,dite_eq_left (And.intro h hd),dite_eq_left hg,read,
      dite_eq_left k.isLt,dite_eq_left hk] using congrArg (fun r ↦ read r j k.val) he
  · exact compare (a.hp j) (a.hz j) hx a.size (a.top j) (show _ ≤ 0 by omega)
      ha hb hm hn (fun k ↦ Fin.elim0 k)

end Grid

variable {α : Type} [DecidableEq α] [Fintype α]

def bucket (g : α → Name L G) (d : Fin (2*L)) : Finset α :=
  univ.filter fun i ↦ (g i).map Sigma.fst = some d

theorem label_weight (a : Grid L G) (F : α → ℝ → ℝ) (i : α) :
    (∑ d : Fin (2*L), if i ∈ bucket (a.name ∘ F) d then 2^d.val else 0) ≤
      a.weight (F i) := by
  simp only [bucket, mem_filter, mem_univ,true_and,Function.comp_apply,Grid.name]
  split
  next h =>
    simp only [Option.map_some,Option.some.injEq,sum_ite_eq,mem_univ,ite_true]
    exact Nat.pow_log_le_self 2 h.1.ne'
  next => simp

theorem weighted (a : Grid L G) (F : α → ℝ → ℝ) :
    ∑ d : Fin (2*L), (bucket (a.name ∘ F) d).card * 2^d.val ≤ ∑ i, a.weight (F i) := by
  refine le_trans ?_ (sum_le_sum fun i _ ↦ label_weight a F i)
  rw [sum_comm]
  simp

variable (g : α → Name L G) (d : Fin (2*L))

omit [DecidableEq α] in
theorem names :
    Nat.clog 2 (((bucket g d).image g).card + 3) ≤
      (2 + 2*L*Nat.clog 2 G)*2^d.val := by
  classical
  let f : Row L G d → Name L G := fun a ↦ some ⟨d,a⟩
  have hf : (bucket g d).image g ⊆ univ.image f := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have he := (mem_filter.mp hi).2
    cases hu : g i with
    | none => simp [hu] at he
    | some p =>
      obtain ⟨e,w⟩ := p
      simp only [hu,Option.map_some,Option.some.injEq] at he
      subst e
      exact mem_image.mpr ⟨w,mem_univ _,rfl⟩
  have hl := (card_le_card hf).trans card_image_le
  simp only [Row,card_univ,Fintype.card_fun,Fintype.card_fin] at hl
  have hu : (G^(2*2^d.val))^L ≤ 2^((2*L*Nat.clog 2 G)*2^d.val) := by
    rw [show 2*L*Nat.clog 2 G*2^d.val = Nat.clog 2 G*(2*2^d.val)*L by ring,
      pow_mul 2 _ L,pow_mul 2 (Nat.clog 2 G)]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) G) _) _
  apply Nat.clog_le_of_le_pow
  rw [add_mul,pow_add]
  have h4 : 4 ≤ 2^(2*2^d.val) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by have := Nat.one_le_two_pow (n := d.val);omega : 2 ≤ 2*2^d.val)
  have hv : 0 < 2^(2*L*Nat.clog 2 G*2^d.val) := by positivity
  exact le_trans (by omega) (Nat.mul_le_mul_right _ h4)

end Profile

end Phase

end ProphetSeparation.Online
