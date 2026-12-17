module

public import ProphetSeparation.Online.Direct.Policy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional events and the cash option

Overflow is charged once at entrance, using the conditional probability of
the entrance event before a phase and its monotone indicator thereafter.
The same sample product bound controls the value of exercising cash.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Direct.Plan

open Finset Real Phase PolyMemory
open scoped BigOperators

variable {n : ℕ} (P : Plan n) {S : Finset (Fin n)} {e : ℕ}

/-- Uniform bound for the probability of missing a phase price. -/
def ξ := exp (-(tests P.η : ℝ) / 2)

/-- Indicator of overflow in the register at e. -/
def bad (e : ℕ) (S : Finset (Fin n)) : ℝ :=
  if (S ∩ P.labels e).card ≤ capacity P.η then 0 else 1

/-- Conditional probability of future overflow, or its indicator after entrance. -/
def risk (e) (S : Finset (Fin n)) :=
  𝔼 R ∈ S.powersetCard (min (top n e) S.card), P.bad e R

/-- Total allowance for overflow. -/
def reserve (S : Finset (Fin n)) := ∑ e ∈ P.ends, P.risk e S

theorem ξ_pos : 0 < P.ξ := exp_pos _

private theorem risk_nn (e S) : 0 ≤ P.risk e S :=
  expect_nonneg fun _ _ ↦ by unfold bad; split <;> norm_num

private theorem current (h : S.card ≤ top n e) : P.risk e S = P.bad e S := by
  rw [risk, min_eq_right h, powersetCard_self, expect_singleton]

private theorem reserve_step (hs : S.Nonempty) :
    (𝔼 i ∈ S, P.reserve (S.erase i)) ≤ P.reserve S := by
  unfold reserve
  rw [expect_sum_comm]
  refine sum_le_sum fun e _ ↦ ?_
  rcases le_or_gt S.card (top n e) with h|h
  · rw [P.current h]
    refine (expect_le_expect (g := fun _ ↦ P.bad e S) fun i hi ↦ ?_).trans_eq (expect_const hs _)
    rw [P.current ((card_le_card (erase_subset i S)).trans h)]
    have hc := card_le_card (inter_subset_inter (erase_subset i S)
      (Subset.rfl : P.labels e ⊆ P.labels e))
    unfold bad
    split_ifs <;> first | omega | norm_num
  · rw [risk, min_eq_left h.le, ← outside_sample h (P.bad e)]
    refine expect_le_expect fun i hi ↦ le_of_eq ?_
    rw [risk, min_eq_left (by rw [card_erase_of_mem hi]; omega)]

theorem reserve_le : P.reserve univ ≤ phases P.η * P.ξ := by
  have hn : (univ : Finset (Fin n)).Nonempty := card_pos.mp (by simpa using P.hn)
  have hh (e) (he : e ∈ P.ends) : P.risk e univ ≤ P.ξ := by
    have ht : top n e ≤ (univ : Finset (Fin n)).card := by simpa using (P.top_bounds he).2
    rw [risk, min_eq_left ht]
    have hc := P.fits he
    refine (Phase.overflow hn ht (subset_univ (P.labels e))
      (K := capacity P.η) (T := tests P.η) (by simpa using hc)).trans ?_
    exact exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (tests P.η)])
  refine (sum_le_sum hh).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr P.count) P.ξ_pos.le

private theorem fits_here (h : P.reserve S < 1) (he : e ∈ P.ends)
    (ht : S.card ≤ top n e) : (S ∩ P.labels e).card ≤ capacity P.η := by
  have hu : P.risk e S ≤ P.reserve S := single_le_sum (fun j _ ↦ P.risk_nn j S) he
  by_contra hc
  rw [P.current ht, bad, ite_eq_right hc] at hu
  exact h.not_ge hu

private theorem reader_eq {read : Reader n} (ha : P.Accurate read) (h : P.reserve S < 1)
    (i) (hi : i ∈ S) :
    read (S.erase i) = P.exactSet (S.erase i) := by
  refine ha _ ?_
  unfold exactSet
  have hc := (card_le_univ S).trans_eq (Fintype.card_fin _)
  have hs := card_erase_add_one hi
  have hu := P.lt_top (s := (S.erase i).card) (by omega) rfl
  refine le_trans (card_le_card (inter_subset_inter (erase_subset i S) Subset.rfl))
    (P.fits_here h (P.member _) ?_)
  omega

private theorem coupled {read : Reader n} (ha : P.Accurate read) (S) :
    P.earned P.exactSet S ≤ P.earned read S + P.reserve S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : 1 ≤ P.reserve S
    · exact (P.earned_le _ S).trans (((P.m.val_mem S).2.trans h).trans
        (le_add_of_nonneg_left (P.earned_nn _ _)))
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simpa [earned, eval, reserve] using sum_nonneg
        (s := P.ends) (fun e _ ↦ P.risk_nn e ∅)
    rw [P.earned_eq _ hs, P.earned_eq read hs]
    refine le_trans ?_ (add_le_add le_rfl (P.reserve_step hs))
    rw [← expect_add_distrib]
    refine expect_le_expect fun i hi ↦ ?_
    have he := P.reader_eq ha (lt_of_not_ge h) i hi
    have hact (v) : P.take P.exactSet (S.erase i) i v = P.take read (S.erase i) i v := by
      simp only [take, threshold, he]
      rfl
    rw [show P.edge P.exactSet (S.erase i) i (P.earned P.exactSet (S.erase i)) =
        P.edge read (S.erase i) i (P.earned P.exactSet (S.erase i)) by simp only [edge, hact]]
    exact P.edge_le _ (sum_nonneg fun _ _ ↦ P.risk_nn _ _) (ih _ (erase_ssubset hi))

/-- At most one unit of normalized reward is lost on an overflowing phase. -/
theorem encoding {read : Reader n} (ha : P.Accurate read) :
    P.earned P.exactSet univ ≤ P.earned read univ + phases P.η * P.ξ :=
  (P.coupled ha _).trans (add_le_add le_rfl P.reserve_le)

/-- Charge the missed terminal price at b and the option premium elsewhere. -/
def cash (S : Finset (Fin n)) :=
  if S.card = P.b then P.price P.b * P.m.miss (P.price P.b) S
  else P.game.V S - P.m.bell P.game.V S

theorem cash_zero (hs : P.b < S.card) (h : S.card ∉ P.ends) :
    P.cash S = 0 := by
  rw [cash, ite_eq_right hs.ne', sub_eq_zero]
  exact P.game.waiting hs (P.unchanged hs h)

private theorem cash_bound (he : e ∈ P.ends) (hs : S.card = e) :
    P.cash S ≤ P.price e *
      𝔼 R ∈ S.powersetCard (if e = P.b then e else e-P.b), P.m.miss (P.price e) R := by
  by_cases h : e = P.b
  · rw [cash, ite_eq_left (hs.trans h), ite_eq_left h, ← hs, powersetCard_self,
      expect_singleton, hs, h]
  have hp : P.b < e := lt_of_le_of_ne (P.shape he).1 (Ne.symm h)
  have hl : P.game.b < S.card := by change P.b < _; omega
  rw [cash, ite_eq_right (by omega), ite_eq_right h, P.game.live hl, P.z_eq, hs, P.self he]
  have ht := Horizon.test P.game (S := S) (k := e-P.b)
    (by change e-P.b + P.b ≤ S.card; omega) (by omega) (P.price e)
  change max (P.price e) (P.game.m.bell P.game.V S) - P.game.m.bell P.game.V S ≤
    P.price e * 𝔼 R ∈ S.powersetCard (e-P.b), P.game.m.miss (P.price e) R
  apply sub_le_iff_le_add.mpr
  refine max_le (by linarith only [ht]) ?_
  exact le_add_of_nonneg_left (mul_nonneg (P.price_mem _).1
    (expect_nonneg fun _ _ ↦ (P.game.m.miss_mem ..).1))

theorem cash_avg (he : e ∈ P.ends) :
    (𝔼 S ∈ slice (Fin n) e, P.cash S) ≤ 2 * P.ξ := by
  have hn : e ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    have := (P.shape he).2.1
    omega
  refine (expect_le_expect (s := slice (Fin n) e)
    fun S hs ↦ P.cash_bound he (mem_slice.mp hs)).trans ?_
  let k := if e = P.b then e else e-P.b
  have hk : k ≤ e := by unfold k; split <;> omega
  rw [← mul_expect, slice, nested hk hn]
  by_cases hp : P.price e = 0
  · rw [hp, zero_mul]
    exact mul_nonneg (by norm_num) P.ξ_pos.le
  have hpos := lt_of_le_of_ne (P.price_mem e).1 (Ne.symm hp)
  have hu : e ≤ 2*k := by
    unfold k
    split
    · omega
    next h =>
      have := P.separated he (lt_of_le_of_ne (P.shape he).1 (Ne.symm h))
      omega
  have hne : 0 < e := by by_contra! h; simp [price, Nat.eq_zero_of_le_zero h] at hp
  have hfull : (univ : Finset (Fin n)).Nonempty := card_pos.mp (by simpa using P.hn)
  have h := failed hfull (hk.trans hn) (P.m.prob (P.price e))
    (fun i _ ↦ P.m.prob_mem _ i)
  rw [card_univ, Fintype.card_fin] at h
  refine mul_le_mul (P.price_mem e).2 (h.trans (exp_le_exp.mpr ?_))
    (expect_nonneg fun _ _ ↦ (P.m.miss_mem ..).1) (by norm_num)
  have hn' := P.hn
  have hle : (tests P.η : ℝ) / 2 ≤ (k : ℝ)/n * P.quota e := by
    have hu' : (e : ℝ) ≤ 2*k := by exact_mod_cast hu
    unfold quota
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α := ℝ) (tests P.η))]
  linarith only [hle, mul_le_mul_of_nonneg_left (P.weak he hpos).le
    (show (0 : ℝ) ≤ k/n by positivity)]

/-- Uniform expected cash charge with t labels remaining. -/
def optionCost (t : ℕ) := 𝔼 S ∈ slice (Fin n) t, P.cash S

theorem cash_total :
    P.optionCost P.b + ∑ s ∈ Ico P.b n, P.optionCost (s+1) ≤
      phases P.η * (2 * P.ξ) := by
  have hb : P.b ≤ n := by have := P.small_cut; omega
  have hsub : P.ends ⊆ Ico P.b (n+1) := by
    intro e he
    have := P.shape he
    exact mem_Ico.mpr ⟨this.1, by omega⟩
  have hzero (t) (ht : t ∈ Ico P.b (n+1)) (he : t ∉ P.ends) : P.optionCost t = 0 := by
    have hl : P.b < t := lt_of_le_of_ne (mem_Ico.mp ht).1
      (by rintro rfl; exact he P.b_mem)
    have h (S) (hs : S ∈ slice (Fin n) t) : P.cash S = 0 :=
      P.cash_zero (by rwa [mem_slice.mp hs]) (by rwa [mem_slice.mp hs])
    rw [optionCost, expect_congr rfl h]
    simp
  have hsum : P.optionCost P.b + ∑ s ∈ Ico P.b n, P.optionCost (s+1) =
      ∑ e ∈ P.ends, P.optionCost e := by
    rw [sum_subset hsub hzero, sum_Ico_eq_sub _ hb,
      sum_Ico_eq_sub _ (by omega), sum_range_succ' P.optionCost n]
    have h := sum_range_succ' P.optionCost P.b
    rw [sum_range_succ] at h
    linarith only [h]
  rw [hsum]
  refine (sum_le_sum (fun _ he ↦ P.cash_avg he)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr P.count)
    (mul_nonneg (by norm_num) P.ξ_pos.le)

/-- The combined exceptional-event allowance fits inside η. -/
theorem rare : 3 * phases P.η * P.ξ ≤ P.η := by
  let L := Nat.clog 2 ⌈1/P.η⌉₊
  have hp := P.pos
  have hb : (1 : ℝ)/2^L ≤ P.η := (div_le_iff₀ (by positivity)).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ hp).mp P.binary)
  refine le_trans ?_ hb
  rw [le_div_iff₀ (by positivity), mul_right_comm]
  have he : (2 : ℝ)^L ≤ exp L := by
    simpa [← exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      exp_one_gt_two.le L
  have ht : 3 * (phases P.η : ℝ) ≤ exp (3 * phases P.η) := by
    linarith [add_one_le_exp (3 * (phases P.η : ℝ))]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul ht he (by positivity) (exp_pos _).le) P.ξ_pos.le).trans ?_
  rw [ξ, ← exp_add, ← exp_add]
  apply exp_le_one_iff.mpr
  unfold tests phases L
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 ⌈1/P.η⌉₊)]

end ProphetSeparation.Online.Direct.Plan
