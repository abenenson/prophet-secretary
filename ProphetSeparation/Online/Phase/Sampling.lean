module

public import ProphetSeparation.Online.Phase.Insertion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset PolyMemory
open scoped BigOperators

namespace Phase


open Real

variable {α : Type} [DecidableEq α] {P : Finset α} {k : ℕ}

/-- One exponential test covers both sampling failures and overflow. -/
theorem mgf (hn : P.Nonempty) (hk : k ≤ P.card) (a b : α → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (hb : ∀ i ∈ P, a i ≤ b i + 1) :
    (𝔼 S ∈ P.powersetCard k, ∏ i ∈ S, a i) ≤ exp ((k:ℝ)/P.card * ∑ i ∈ P, b i) := by
  have h := expect_le_expect hb
  rw [expect_add_distrib,expect_const hn] at h
  have he := h.trans (add_one_le_exp _)
  refine (expect_prod_le_pow hk ha).trans ((pow_le_pow_left₀ (expect_nonneg ha) he k).trans_eq ?_)
  rw [← exp_nat_mul,expect_eq_sum_div_card,div_mul_eq_mul_div,mul_div_assoc]

omit [DecidableEq α] in
private theorem neg_exp (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    exp (-x) ≤ -x/2+1 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have ha := mul_le_mul_of_nonneg_right (add_one_le_exp x)
    (show 0 ≤ -x/2+1 by linarith [hx.2])
  nlinarith [hx.1,hx.2]

theorem thin (hn : P.Nonempty) (hk : k ≤ P.card) (a : α → ℝ)
    (ha : ∀ i ∈ P, a i ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 S ∈ P.powersetCard k, exp (-∑ i ∈ S, a i)) ≤
      exp (-((k:ℝ)/P.card * ∑ i ∈ P, a i)/2) := by
  simp_rw [← sum_neg_distrib,exp_sum]
  refine (mgf hn hk (fun i ↦ exp (-a i)) (fun i ↦ -a i/2)
    (fun _ _ ↦ (exp_pos _).le) (fun i hi ↦ neg_exp _ (ha i hi))).trans_eq ?_
  rw [← sum_div,sum_neg_distrib]
  congr 1;ring

theorem failed (hn : P.Nonempty) (hk : k ≤ P.card) (a : α → ℝ)
    (ha : ∀ i ∈ P, a i ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 S ∈ P.powersetCard k, ∏ i ∈ S, (1-a i)) ≤
      exp (-((k:ℝ)/P.card * ∑ i ∈ P, a i)) := by
  refine (mgf hn hk _ (fun i ↦ -a i) (fun i hi ↦ sub_nonneg.mpr (ha i hi).2)
    (fun _ _ ↦ by linarith)).trans_eq ?_
  rw [sum_neg_distrib,mul_neg]

theorem overflow (hn : P.Nonempty) (hk : k ≤ P.card) {A : Finset α} (ha : A ⊆ P)
    {K : ℕ} {T : ℝ} (hcap : 4*((k:ℝ)/P.card*A.card) + 2*T ≤ K) :
    (𝔼 S ∈ P.powersetCard k, if (S ∩ A).card ≤ K then (0:ℝ) else 1) ≤ exp (-(2*T)) := by
  let f (i : α) : ℝ := if i ∈ A then 1 else 0
  have hf (i) (_ : i ∈ P) : exp (f i) ≤ 2*f i + 1 := by
    unfold f
    split <;> norm_num; linarith [exp_one_lt_three]
  have hs (S : Finset α) : ∑ i ∈ S, f i = ((S ∩ A).card:ℝ) := by
    simp [f]
  have h := mgf hn hk (fun i ↦ exp (f i)) (fun i ↦ 2*f i)
    (fun i _ ↦ (exp_pos _).le) hf
  rw [← mul_sum,hs,inter_eq_right.mpr ha] at h
  refine (expect_le_expect (g := fun S ↦ exp (-(K:ℝ)) * ∏ i ∈ S, exp (f i)) ?_).trans ?_
  · intro S _
    rw [← exp_sum,hs,← exp_add]
    split
    · exact (exp_pos _).le
    next h' =>
      apply one_le_exp_iff.mpr
      have h'' : (K:ℝ) < (S ∩ A).card := by exact_mod_cast lt_of_not_ge h'
      linarith
  · rw [← mul_expect]
    refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
    rw [← exp_add]
    apply exp_le_exp.mpr
    linarith only [hcap,show 0 ≤ (k:ℝ)/P.card*A.card by positivity]

def tiny (L : ℕ) : ℝ := 1/2^L

theorem tiny_pos (L) : 0 < tiny L := by unfold tiny; positivity

theorem union_tiny {L : ℕ} {T : ℝ} (h : (200:ℝ)*(L+1) ≤ T) :
    2*(L:ℝ)*exp (1-T/8) ≤ tiny L := by
  rw [tiny,le_div_iff₀ (by positivity : (0:ℝ)<2^L),mul_right_comm]
  have he : (2:ℝ)^L ≤ exp L := by
    simpa [← exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) exp_one_gt_two.le L
  have ha : 2*(L:ℝ) ≤ exp (2*L) := by linarith [add_one_le_exp (2*(L:ℝ))]
  refine le_trans (mul_le_mul (mul_le_mul ha he (by positivity) (by positivity))
    le_rfl (exp_pos _).le (by positivity)) ?_
  rw [← exp_add,← exp_add]
  exact exp_le_one_iff.mpr (by linarith)


end Phase

end ProphetSeparation.Online
