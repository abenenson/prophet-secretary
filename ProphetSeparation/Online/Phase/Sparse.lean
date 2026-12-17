module

public import ProphetSeparation.Online.Phase.Budget
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
The proof here uses a single residue modulo a prime in place of a list
of sums of binary vectors. A coefficient is assigned to each group.
One linear form separates all multiplicity vectors below the capacity,
by counting the exceptional forms for each pair of padded words.
The total is additive even above the capacity, so a deletion is always
implemented by subtraction. Only decoding needs the capacity condition.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

namespace Phase


namespace Sparse

variable {β : Type} [Fintype β] [DecidableEq β] {p : ℕ} [Fact p.Prime]

def score (a : β → ℕ) (w : β → ZMod p) := ∑ i, (a i : ZMod p) * w i

private theorem vary (a : β → ℕ) (w : β → ZMod p) (i : β) (t : ZMod p) :
    score a (fun j ↦ w j + if j = i then t else 0) = score a w + (a i : ZMod p) * t := by
  simp [score, mul_add, sum_add_distrib, mul_ite]

def bad (p : ℕ) [Fact p.Prime] (a b : β → ℕ) :=
  (univ : Finset (β → ZMod p)).filter (fun w ↦ a ≠ b ∧ score a w = score b w)

private theorem small (a b : β → ℕ) (ha : ∀ i, a i < p) (hb : ∀ i, b i < p) :
    (bad p a b).card * p ≤ Fintype.card (β → ZMod p) := by
  by_cases h : a = b
  · simp [bad,h]
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp h
  have hn : (a i : ZMod p) ≠ b i := by
    intro he
    apply hi
    simpa only [ZMod.val_natCast_of_lt (ha i), ZMod.val_natCast_of_lt (hb i)] using
      congrArg ZMod.val he
  let f : (β → ZMod p) × ZMod p → β → ZMod p :=
    fun x j ↦ x.1 j + if j = i then x.2 else 0
  conv_lhs => rhs; rw [← ZMod.card p, ← card_univ]
  rw [← card_product, ← card_univ]
  refine card_le_card_of_injOn f (fun _ _ ↦ mem_univ _) ?_
  rintro ⟨v,t⟩ hx ⟨w,u⟩ hy he
  have hv := (mem_filter.mp (mem_product.mp hx).1).2.2
  have hw := (mem_filter.mp (mem_product.mp hy).1).2.2
  have ht : t = u := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    simpa only [f, vary, hv, hw, add_sub_add_left_eq_sub, sub_mul] using
      congrArg (fun l ↦ score a l - score b l) he
  subst u
  have : v = w := funext fun j ↦ add_right_cancel (congrFun he j)
  rw [this]

variable {K : ℕ}

def vector (f : Fin K → Option β) (i : β) : ℕ :=
  (univ.filter (fun j ↦ f j = some i)).card

private theorem separate (hp : (Fintype.card β + 2)^(2*K) < p) :
    ∃ w : β → ZMod p, ∀ a b : Fin K → Option β,
      score (vector a) w = score (vector b) w → vector a = vector b := by
  let B := (Fin K → Option β) × (Fin K → Option β)
  let E : B → Finset (β → ZMod p) := fun x ↦ bad p (vector x.1) (vector x.2)
  have hk : K < p := lt_of_lt_of_le (Nat.lt_two_pow_self)
    ((show 2^K ≤ (Fintype.card β + 2) ^ (2*K) by gcongr <;> omega).trans hp.le)
  have hlo (a : Fin K → Option β) (i : β) : vector a i < p :=
    lt_of_le_of_lt (by simpa [vector] using (card_filter_le (univ : Finset (Fin K)) (fun j ↦ a j = some i))) hk
  have hB : Fintype.card B < p := by
    simp only [B,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
    rw [two_mul,pow_add] at hp
    exact lt_of_le_of_lt (by gcongr <;> omega) hp
  have hl : (univ.biUnion E).card < (univ : Finset (β → ZMod p)).card := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
    refine lt_of_le_of_lt (Nat.mul_le_mul_right p card_biUnion_le) ?_
    rw [Finset.sum_mul]
    refine lt_of_le_of_lt (sum_le_sum fun x _ ↦ small _ _ (hlo x.1) (hlo x.2)) ?_
    rw [sum_const,smul_eq_mul,card_univ,card_univ,mul_comm _ p]
    exact Nat.mul_lt_mul_of_pos_right hB Fintype.card_pos
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hl
  refine ⟨w,fun a b he ↦ ?_⟩
  by_contra h
  exact hw (mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,h,he⟩⟩)


variable {α : Type}

def counts (g : α → β) (S : Finset α) (b : β) : ℕ :=
  (S.filter (fun i ↦ g i = b)).card

omit [Fintype β] in
private theorem pad (g : α → β) (S : Finset α) (h : S.card ≤ K) :
    ∃ a : Fin K → Option β, counts g S = vector a := by
  classical
  let e : S ↪ Fin K := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa using h))
  let f : S → Option β := fun i ↦ some (g i)
  let a : Fin K → Option β := Function.extend e f (fun _ ↦ none)
  refine ⟨a,?_⟩
  funext b
  simp only [vector,counts,card_filter]
  rw [sum_subtype (p := (· ∈ S)) S (fun _ ↦ Iff.rfl)]
  refine Eq.trans ?_ (sum_subset (subset_univ (univ.map e)) ?_)
  · rw [sum_map]
    exact sum_congr rfl (fun i _ ↦ by simp [a,e.injective.extend_apply,f])
  · intro j _ hj
    have hne : ¬∃ i, e i = j := by simpa using hj
    simp [a,Function.extend_apply' _ _ _ hne]

private theorem score_counts (g : α → β) (S : Finset α) (w : β → ZMod p) :
    score (counts g S) w = ∑ i ∈ S, w (g i) := by
  rw [score,← sum_fiberwise' S g w]
  simp [counts]

/-- A group label has one fixed residue. Two subpopulations of size at most
K with the same sum have identical counts for every group. -/
theorem code (K : ℕ) (g : α → β) :
    ∃ p : ℕ, 0 < p ∧ p ≤ 2 ^ (2*K*Nat.clog 2 (Fintype.card β + 2)+1) ∧
      ∃ w : β → ZMod p, ∀ S T : Finset α, S.card ≤ K → T.card ≤ K →
        (∑ i ∈ S, w (g i)) = (∑ i ∈ T, w (g i)) → counts g S = counts g T := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul
    ((Fintype.card β + 2)^(2*K)) (by positivity)
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp.pos,hu.trans ?_,?_⟩
  · rw [pow_succ,mul_comm 2 ((Fintype.card β + 2) ^ (2*K)),
      mul_comm (2*K) (Nat.clog _ _),pow_mul 2]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_left
    exact Nat.le_pow_clog (by decide : 1 < 2) _
  obtain ⟨w,hw⟩ := separate hl
  refine ⟨w,fun S T hS hT he ↦ ?_⟩
  rw [← score_counts g S,← score_counts g T] at he
  obtain ⟨a,ha⟩ := pad g S hS
  obtain ⟨b,hb⟩ := pad g T hT
  rw [ha,hb] at he ⊢
  exact hw a b he

end Sparse

end Phase

end ProphetSeparation.Online
