module

public import ProphetSeparation.Online.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

namespace Sample
theorem front {α : Type*} [DecidableEq α] {S : Finset α} {b : ℕ}
    (h : b < S.card) (f : Finset α → ℝ) :
    S.card * Sample.avg S b f = ∑ i ∈ S, Sample.avg (S.erase i) b f := by
  have hp : 0 < S.card := by omega
  unfold avg
  rw [show S.card-b = S.card-b-1+1 by omega,drop,step,
    mul_div_cancel₀ _ (by positivity)]
  exact sum_congr rfl fun i hi ↦ by rw [card_erase_of_mem hi,Nat.sub_right_comm]

end Sample

/-- Weak test in the reserved suffix, including atoms at the price. -/
def qual (L : Law) (t : ℝ) : ℝ := L.mean fun v ↦ if t ≤ v then 1 else 0

theorem qual_mem (L : Law) (t : ℝ) : qual L t ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg fun v hv ↦ mul_nonneg (L.mass_nonneg v hv) (by dsimp; split <;> simp), ?_⟩
  refine le_trans (sum_le_sum fun v hv ↦ ?_) L.total.le
  exact mul_le_of_le_one_right (L.mass_nonneg v hv) (by dsimp; split <;> simp)

theorem mean_const_add (L : Law) (f : ℝ → ℝ) (z : ℝ) :
    L.mean (fun v ↦ f v + z) = L.mean f + z := by
  unfold Law.mean
  simp only [mul_add,sum_add_distrib,← sum_mul,L.total,one_mul]

theorem weak_pay (L : Law) (t x : ℝ) :
    t * (1 - (1-qual L t)*x) =
      L.mean (fun v ↦ if t ≤ v then t else t * (1-x)) := by
  have he : L.mean (fun v ↦ if t ≤ v then t else t * (1-x)) =
      t*x*qual L t + t*(1-x) := by
    conv_rhs => rhs; rw [← fixed_mean L (t*(1-x))]
    unfold qual Law.mean
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by dsimp; split <;> ring
  rw [he]; ring

theorem nonneg_play {n : ℕ} (I : Instance n) (π : Policy n) (k : ℕ)
    (S : Finset (Fin n)) (h : History n) : 0 ≤ play I π k S h := by
  induction k generalizing S h with
  | zero => exact le_rfl
  | succ k ih =>
    rw [play,nextMean]
    refine div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun v hv ↦
      mul_nonneg ((I i).mass_nonneg _ hv) ?_) (by positivity)
    dsimp
    split
    · exact (I i).value_nonneg _ hv
    · exact ih _ _

namespace Market
variable {n : ℕ} (m : Market n)

/-- Rank and designation flags recover the remaining named identities
after the present offer, and the number of remaining active light slots. -/
def rule {k : ℕ} (K : Finset (Fin n)) (hk : K.card ≤ k) (b : ℕ) (t : ℝ) : Rule n k where
  K := K
  budget := hk
  test r seen i v :=
    if n-r ≤ b then decide (t ≤ v) else
      let C := (K \ seen).erase i
      decide (m.W C (n-r-1-b-C.card) < v)

variable {k : ℕ} {K : Finset (Fin n)} (hk : K.card ≤ k) (b : ℕ) (t : ℝ)

theorem legal : General.Admissible (m.rule K hk b t).policy := by
  intro X _ l _ i v hv
  rcases isEmpty_or_nonempty X with h|h
  · simp [Set.eq_empty_of_isEmpty]
  let x := Classical.choice h
  simp only [Rule.policy,rule,General.observe,List.length_map]
  have he (y : X) : remaining (General.observe l y) = remaining (General.observe l x) :=
    General.remaining_observe l y x
  unfold General.observe at he
  simp_rw [he]
  split <;> simp only [decide_eq_true_eq]
  · exact measurableSet_le measurable_const hv
  · exact measurableSet_lt measurable_const hv

def failure (S : Finset (Fin n)) := ∏ i ∈ S, (1-qual (m.I i) t)

theorem finish (j : ℕ) (S : Finset (Fin n)) (h : History n)
    (hs : S.card = j) (hh : h.length+j = n) (hb : j ≤ b) :
    t * (1-m.failure t S) ≤ play m.I (m.rule K hk b t).policy j S h := by
  induction j generalizing S h with
  | zero => simp [failure,card_eq_zero.mp hs,play]
  | succ j ih =>
    rw [play,nextMean,le_div_iff₀ (by rw [hs]; positivity),mul_comm,← nsmul_eq_mul,
      ← sum_const]
    refine sum_le_sum fun i hi ↦ ?_
    have he : m.failure t S = (1-qual (m.I i) t) * m.failure t (S.erase i) :=
      (mul_prod_erase S _ hi).symm
    rw [he,weak_pay]
    refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ ((m.I i).mass_nonneg v hv)
    simp only [Rule.policy,rule,ite_eq_left (by omega : n-h.length ≤ b),decide_eq_true_eq]
    split
    · assumption
    · exact ih _ _ (by rw [card_erase_of_mem hi,hs]; rfl) (by simp; omega) (by omega)

def allowance (S : Finset (Fin n)) :=
  Sample.avg S b (fun R ↦ m.q-t + t * m.failure t R)

theorem allowance_nn (S : Finset (Fin n)) (hb : b ≤ S.card) (ht : t ∈ Set.Icc 0 m.q) :
    0 ≤ m.allowance b t S := by
  have hn (R : Finset (Fin n)) : 0 ≤ m.failure t R :=
    prod_nonneg fun i _ ↦ sub_nonneg.mpr (qual_mem (m.I i) t).2
  exact (Sample.const hb 0).symm.le.trans
    (Sample.mono hb fun R _ _ ↦ add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 (hn R)))

end Market

end ProphetSeparation.Online
