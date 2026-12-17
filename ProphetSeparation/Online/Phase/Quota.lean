module

public import ProphetSeparation.Online.Phase.Prices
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

variable {n e j L : ℕ} {T : ℝ}
def quota (n e : ℕ) (T : ℝ) (j : ℕ) := T * 2^j * n / e

theorem quota_scale (he : 0 < e) (hn : e ≤ n) (T : ℝ) (j : ℕ) :
    (e:ℝ)/n*quota n e T j = T*2^j := by
  have hn' := he.trans_le hn
  unfold quota
  field_simp

theorem quota_ge (he : 0 < e) (hn : e ≤ n) (ht : 1 ≤ T) (j : ℕ) :
    1 ≤ quota n e T j := by
  rw [quota,le_div_iff₀ (by positivity : (0:ℝ)<e),one_mul]
  exact (Nat.cast_le.mpr hn).trans (le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ (by norm_num))))

namespace Market
variable (m : Market n)

def floorAt (e : ℕ) (T : ℝ) (j : ℕ) := m.price (quota n e T j)

def slack (e : ℕ) (T : ℝ) (j : ℕ) (S : Finset (Fin n)) : ℝ :=
  if 0 < m.floorAt e T j then
    exp (1 - (∑ i ∈ S, m.prob (m.floorAt e T j) i)/(4*2^j))
  else 0

theorem slack_nn (S) : 0 ≤ m.slack e T j S := by unfold slack; split <;> positivity

theorem enough (he : 0 < e) (hn : e ≤ n) (ht : 1 ≤ T)
    (hz : 0 < m.floorAt e T j) :
    T*2^j ≤ (e:ℝ)/n * ∑ i, m.prob (m.floorAt e T j) i ∧ T*2^j ≤ e := by
  have h := (m.price_weak (quota_ge he hn ht j) hz).le
  have hh : T*2^j ≤ (e:ℝ)/n * ∑ i, m.prob (m.floorAt e T j) i :=
    (quota_scale he hn T j).symm.le.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have h' : ∑ i, m.prob (m.floorAt e T j) i ≤ n :=
    (sum_le_sum fun i _ ↦ (m.prob_mem _ i).2).trans_eq (by simp)
  exact ⟨hh,hh.trans ((mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq
    (div_mul_cancel₀ _ (by exact_mod_cast (he.trans_le hn).ne')))⟩

theorem slack_mean (he : 0 < e) (hn : e ≤ n) (ht : 1 ≤ T) (j) :
    (𝔼 S ∈ slice (Fin n) e, m.slack e T j S) ≤ exp (1-T/8) := by
  let z := m.floorAt e T j
  by_cases hz : 0 < z
  · let p (i) := m.prob z i / (4*2^j)
    have hp (i) (_ : i ∈ univ) : p i ∈ Set.Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (m.prob_mem _ i).1 (by positivity),(div_le_one (by positivity)).mpr ?_⟩
      exact (m.prob_mem _ i).2.trans (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ (by norm_num)))
    have h (S) : m.slack e T j S = exp 1 * exp (-∑ i ∈ S, p i) := by
      rw [slack,ite_eq_left hz,sub_eq_add_neg,exp_add]
      simp only [p,← sum_div,z]
    rw [expect_congr rfl (fun S _ ↦ h S),← mul_expect]
    have hn' : 0 < n := he.trans_le hn
    refine (mul_le_mul_of_nonneg_left
      (thin (P := univ) (card_pos.mp (by simpa)) (by simpa : e ≤ (univ : Finset (Fin n)).card)
        p hp) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,card_univ,Fintype.card_fin]
    simp only [p,z,← sum_div,← mul_div_assoc]
    have hq := (m.enough he hn ht hz).1
    have hu : T/4 ≤ ((e:ℝ)/n * ∑ i, m.prob (m.floorAt e T j) i)/(4*2^j) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hq])
    linarith only [hu]
  · unfold z at hz
    simp only [slack,ite_eq_right hz,expect_const_zero]
    exact (exp_pos _).le

theorem floor_loss (he : 0 < e) (hn : e ≤ n) (ht : 1 ≤ T) :
    let z := m.floorAt e T 0
    (𝔼 S ∈ slice (Fin n) e, (z*m.miss z S)^2) ≤ 4*exp (1-T/8) := by
  intro z
  have h : ∀ S ∈ slice (Fin n) e, (z*m.miss z S)^2 ≤ 4*m.slack e T 0 S := by
    intro S _
    have h0 : z ∈ Set.Icc (0:ℝ) 2 := m.price_mem _
    by_cases hz : 0 < z
    · have hm : m.miss z S ≤ m.slack e T 0 S := by
        have ha := prod_le_prod₀ (s := S) (f := fun i ↦ 1-m.prob z i)
          (g := fun i ↦ exp (-m.prob z i))
          (fun i _ ↦ sub_nonneg.mpr (m.prob_mem _ i).2)
          (fun i _ ↦ by linarith only [add_one_le_exp (-m.prob z i)])
        rw [← exp_sum,sum_neg_distrib] at ha
        refine ha.trans ?_
        rw [slack,ite_eq_left hz,exp_le_exp,pow_zero]
        change -(∑ i ∈ S, m.prob z i) ≤ 1 - (∑ i ∈ S, m.prob z i)/(4*1)
        linarith [show 0 ≤ ∑ i ∈ S, m.prob z i from sum_nonneg fun i _ ↦ (m.prob_mem _ i).1]
      rw [mul_pow]
      have hh := m.miss_mem z S
      exact mul_le_mul (by nlinarith [h0.1,h0.2])
        ((show m.miss z S ^ 2 ≤ m.miss z S by nlinarith [hh.1,hh.2]).trans hm) (sq_nonneg _) (by norm_num)
    · have hh := le_antisymm (le_of_not_gt hz) h0.1
      rw [hh,zero_mul,zero_pow (by decide)]
      exact mul_nonneg (by norm_num) (m.slack_nn S)
  exact (expect_le_expect h).trans (by rw [← mul_expect];gcongr;exact m.slack_mean he hn ht _)


theorem follow (he : 0 < e) (hn : e ≤ n) (ht : 4 ≤ T)
    {S : Finset (Fin n)} (hs : S.card = e) {i : Fin n} (hi : i ∈ S)
    {r : ℕ} (hr : r < e) (hr' : e/(2^(j+1)) ≤ r) :
    let z := m.floorAt e T j
    (𝔼 R ∈ (S.erase i).powersetCard r, z*m.miss z R) ≤ 2*m.slack e T j S := by
  intro z
  by_cases hz : 0 < z
  · have hq := (m.enough he hn (by linarith : 1 ≤ T) hz).2
    have h4 : 4*2^j ≤ e := by
      have hh : (4:ℝ)*2^j ≤ e := (mul_le_mul_of_nonneg_right ht (by positivity)).trans hq
      exact_mod_cast hh
    have hrn : e < (r+1)*(2^(j+1)) := (Nat.div_lt_iff_lt_mul (by positivity)).mp
      (Nat.lt_succ_of_le hr')
    rw [pow_succ] at hrn
    have hlow : e ≤ 4*2^j*r := by nlinarith
    have he' : 1 < e := by have := Nat.one_le_two_pow (n := j);omega
    have h1 : 0 < (S.erase i).card := by rw [card_erase_of_mem hi,hs];omega
    have h2 : r ≤ (S.erase i).card := by rw [card_erase_of_mem hi,hs];omega
    have h3 : 1/((4:ℝ)*2^j) ≤ (r:ℝ)/(S.erase i).card := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast (show (S.erase i).card ≤ 4*2^j*r from
        (card_le_card (erase_subset i S)).trans (hs.le.trans hlow))
    have hu := failed (card_pos.mp h1) h2 _ (fun i _ ↦ m.prob_mem z i)
    rw [← mul_expect,slack,ite_eq_left hz]
    refine mul_le_mul (m.price_mem _).2 (hu.trans ?_) (expect_nonneg fun R _ ↦
      (m.miss_mem z R).1) (by norm_num)
    rw [exp_le_exp,← add_sum_erase _ _ hi,add_div]
    have hi' : m.prob z i / (4*2^j) ≤ 1 := (div_le_one (by positivity)).mpr
      ((m.prob_mem _ i).2.trans (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ (by norm_num))))
    have hp := mul_le_mul_of_nonneg_right h3 (sum_nonneg (s := S.erase i)
      fun i _ ↦ (m.prob_mem z i).1)
    rw [one_div,inv_mul_eq_div] at hp
    unfold z at *
    linarith only [hi',hp]
  · have h0 := le_antisymm (le_of_not_gt hz) (m.price_mem _).1
    rw [← mul_expect,h0,zero_mul]
    exact mul_nonneg (by norm_num) (m.slack_nn S)

end Market

end Phase

end ProphetSeparation.Online
