module

public import ProphetSeparation.Online.Suffix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

namespace Market
variable {n : ℕ} (m : Market n)

variable {k : ℕ} (K : Finset (Fin n)) (hk : K.card ≤ k) (b : ℕ) (t : ℝ)

/-- The prefix reward with fallback on the event of a light suffix, zero
off this event. It is evaluated over all orders. -/
def funded (S : Finset (Fin n)) :=
  weight S.card (S \ K).card b * m.F false (K ∩ S) ((S \ K).card-b) (S \ K)

def tag (S : Finset (Fin n)) :=
  m.W (K ∩ S) (S.card-b-(K ∩ S).card)

def portion (S : Finset (Fin n)) (i : Fin n) :=
  let A := S.erase i
  weight A.card (A \ K).card b *
    U (m.I i) false (m.tag K b A) (m.F false (K ∩ A) ((A \ K).card-b) (A \ K))

theorem portion_sum (S : Finset (Fin n)) (hb : b < S.card) (hr : b ≤ (S \ K).card) :
    S.card * m.funded K b S = ∑ i ∈ S, m.portion K b S i := by
  let C := K ∩ S
  let R := S \ K
  have hd : Disjoint C R := by
    exact disjoint_left.mpr fun i hi hj ↦ (mem_sdiff.mp hj).2 (mem_inter.mp hi).1
  have hu : C ∪ R = S := by ext; simp [C,R]; tauto
  have he (A : Finset (Fin n)) : A.card-b-(K ∩ A).card = (A \ K).card-b := by
    have h := card_sdiff_add_card_inter A K
    rw [inter_comm K]; omega
  have hsum : (∑ i ∈ S, m.portion K b S i) =
      (∑ i ∈ C, m.portion K b S i) + ∑ i ∈ R, m.portion K b S i := by
    rw [← sum_union hd,hu]
  rw [hsum,funded,m.weighted_row C R (by rw [← card_union_of_disjoint hd,hu]) hb hr]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi ↦ ?_) (sum_congr rfl fun i hi ↦ ?_)
  · have h := mem_inter.mp hi
    have er : (S.erase i) \ K = S \ K := by ext j; simp; grind
    simp only [portion,tag,he]
    simp only [card_erase_of_mem h.2,inter_erase,er,C,R]
  · have h := mem_sdiff.mp hi
    have er : (S.erase i) \ K = R.erase i := by ext j; simp [R]; grind
    have ec : K ∩ (S.erase i) = K ∩ S := by ext j; simp; grind
    simp only [portion,tag,he]
    simp only [card_erase_of_mem h.1,ec,er,card_erase_of_mem hi,
      show R.card-1-b = R.card-b-1 by omega,C]

private theorem portion_le (S : Finset (Fin n)) (h : History n) (i : Fin n)
    (hh : h.length + S.card = n) (hs : remaining h = S) (hi : i ∈ S)
    (hb : b < S.card) (ht : 0 ≤ m.allowance b t (S.erase i))
    (ih : ∀ v, m.funded K b (S.erase i) ≤
      play m.I (m.rule K hk b t).policy (S.card-1) (S.erase i) ((i,v)::h) +
        m.allowance b t (S.erase i)) :
    m.portion K b S i ≤
      (m.I i).mean (fun v ↦ if (m.rule K hk b t).policy h i v then v else
        play m.I (m.rule K hk b t).policy (S.card-1) (S.erase i) ((i,v)::h)) +
      m.allowance b t (S.erase i) := by
  have he : K \ (K \ remaining h) = K ∩ S := by ext; simp [hs]
  have policy (v : ℝ) : (m.rule K hk b t).policy h i v =
      decide (m.tag K b (S.erase i) < v) := by
    simp only [Rule.policy,rule,tag,show n-h.length = S.card by omega,
      ite_eq_right hb.not_ge,he,inter_erase,card_erase_of_mem hi]
  rw [← mean_const_add]
  unfold portion
  simp only [U, Bool.false_eq_true, ↓reduceIte]
  rw [test_mean,Law.mean,Law.mean,mul_sum]
  refine sum_le_sum fun v hv ↦ ?_
  simp only [policy,decide_eq_true_eq]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ((m.I i).mass_nonneg _ hv)
  split
  · exact (mul_le_of_le_one_left ((m.I i).value_nonneg v hv)
      (weight_mem (card_le_card sdiff_subset)).2).trans (le_add_of_nonneg_right ht)
  · exact ih v

/-- Compare the actual reward plus the unconditional fallback allowance
with the weighted prefix value, including histories off the good event. -/
theorem realized (ht : t ∈ Set.Icc 0 m.q) (S : Finset (Fin n)) (h : History n)
    (hh : h.length + S.card = n) (hs : remaining h = S) (hb : b ≤ S.card) :
    m.funded K b S ≤
      play m.I (m.rule K hk b t).policy S.card S h + m.allowance b t S := by
  induction S using Finset.strongInductionOn generalizing h with
  | _ S ih =>
    by_cases hr : b ≤ (S \ K).card
    · rcases hb.eq_or_lt with he|he
      · have hR : S \ K = S := eq_of_subset_of_card_le sdiff_subset (by omega)
        have hC : K ∩ S = ∅ := by
          apply card_eq_zero.mp
          have := card_sdiff_add_card_inter S K
          rw [inter_comm]; omega
        have hfin := m.finish hk b t S.card S h rfl hh he.ge
        rw [funded,hC,hR,he,Nat.sub_self,F_empty,allowance,Sample.full]
        simp only [weight,Nat.choose_self,Nat.cast_one,div_one,one_mul]
        rw [he] at hfin
        linarith only [hfin]
      apply le_of_mul_le_mul_left _ (by exact_mod_cast (by omega : 0 < S.card) : 0 < (S.card:ℝ))
      have hp : S.card = S.card-1+1 := by omega
      have eq : S.card * play m.I (m.rule K hk b t).policy S.card S h =
          ∑ i ∈ S, (m.I i).mean (fun v ↦ if (m.rule K hk b t).policy h i v then v else
            play m.I (m.rule K hk b t).policy (S.card-1) (S.erase i) ((i,v)::h)) := by
        conv_lhs => rhs; rw [hp,play,nextMean]
        rw [mul_div_cancel₀ _ (by exact_mod_cast (by omega : S.card ≠ 0))]
      rw [portion_sum _ _ _ _ he hr,mul_add,eq,allowance,Sample.front he,← sum_add_distrib]
      refine sum_le_sum fun i hi ↦ m.portion_le K hk b t S h i hh hs hi he
        (m.allowance_nn b t _ (by rw [card_erase_of_mem hi]; omega) ht) (fun v ↦ ?_)
      rw [← card_erase_of_mem hi]
      exact ih _ (erase_ssubset hi) _ (by simp [card_erase_of_mem hi]; omega)
        (by rw [remaining,hs]) (by rw [card_erase_of_mem hi]; omega)
    · rw [funded,weight,Nat.choose_eq_zero_of_lt (by omega : (S \ K).card < b),
        Nat.cast_zero,zero_div,zero_mul]
      exact add_nonneg (nonneg_play _ _ _ _ _) (m.allowance_nn b t S hb ht)

end Market

end ProphetSeparation.Online
