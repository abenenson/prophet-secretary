module

public import ProphetSeparation.Online.Direct.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-linear writable memory for the finite prophet secretary problem

`exists_controller_ge_of_directBits` constructs a date-free controller with no flags.
The bound `directBits_le` counts its mutable state. The read-only conditional
mean tables may require unrestricted preprocessing.

`Phase.Market` measures values in units of the instance's online optimum.
For each phase, `Plan.reserve` in `Cost` charges the conditional probability
of a future overflow, with tail bound ξ = exp(−T/2). The proof of
`Plan.ideal` telescopes the mean positive part of the remaining payoff
error over successive subset sizes.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Direct

open Finset Phase PolyMemory WidthBarrier
open scoped BigOperators

variable {n : ℕ}

namespace Plan
variable (P : Plan n) {e s : ℕ}

/-- Ordinary action loss averaged over the arrival, mark and following set. -/
def action (e s : ℕ) :=
  𝔼 i, (P.m.I i).mean fun v ↦
    loss (univ.erase i) (P.labels e) P.game.V (v / P.m.o) s

private theorem regret_nn (x y z) : 0 ≤ regret x y z := by
  unfold regret
  split
  · exact sub_nonneg.mpr (le_max_left _ _)
  · exact sub_nonneg.mpr (le_max_right _ _)

private theorem action_nn (e s) : 0 ≤ P.action e s :=
  expect_nonneg fun i _ ↦ sum_nonneg fun v hv ↦
    mul_nonneg ((P.m.I i).mass_nonneg v hv) (expect_nonneg fun _ _ ↦ regret_nn ..)

/-- The singleton phase has no uncertainty. -/
def scale (e : ℕ) : ℝ := if e = 0 then 0 else 2 * tolerance P.η

private theorem fixed (he : e ∈ P.ends) (i : Fin n) (v : ℝ) :
    (∑ s ∈ Ico e (top n e),
      loss (univ.erase i) (P.labels e) P.game.V (v / P.m.o) s) ≤
        P.scale e * top n e * (if P.price e < v / P.m.o then 1 else 0) := by
  have hd : 0 ≤ P.scale e := by
    unfold scale
    have := tolerance_pos P.pos
    split <;> positivity
  have ha : top n e ≤ (univ.erase i).card + 1 := by
    rw [card_erase_add_one (mem_univ i), card_univ, Fintype.card_fin]
    exact (P.top_bounds he).2
  refine phase_loss (P.top_bounds he).1.le ha hd P.game.monotone ?_ ?_
  · intro R hr
    refine le_trans ?_ (P.game.floor R)
    rw [P.z_eq]
    exact P.price_mono (P.le_owner he hr)
  · intro s hs
    by_cases hz : e = 0
    · intro R _ j _ hj
      simp [labels, Game.designated, hz] at hj
    rw [scale, ite_eq_right hz]
    exact P.game.swaps _ (mem_Ico.mp hs).1 _

private theorem average (he : e ∈ P.ends) (i : Fin n) :
    (∑ s ∈ Ico e (top n e), (P.m.I i).mean fun v ↦
      loss (univ.erase i) (P.labels e) P.game.V (v / P.m.o) s) ≤
        P.scale e * top n e * Flags.tail (P.m.I i) (P.price e * P.m.o) := by
  unfold Flags.tail Law.mean
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun v hv ↦ ?_
  rw [← mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ((P.m.I i).mass_nonneg v hv)
  simpa only [lt_div_iff₀ (show 0 < P.m.o from P.m.pos)] using P.fixed he i v

private theorem phase_total (he : e ∈ P.ends) :
    (∑ s ∈ Ico e (top n e), P.action e s) ≤ 8 * tests P.η * tolerance P.η := by
  have ht := tolerance_pos P.pos
  have hn := P.hn
  unfold action
  rw [← expect_sum_comm]
  refine (expect_le_expect (s := univ) (fun i _ ↦ P.average he i)).trans ?_
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, ← mul_sum]
  by_cases hz : e = 0
  · rw [scale, ite_eq_left hz, zero_mul, zero_mul, zero_div]
    positivity
  have hp := Nat.pos_of_ne_zero hz
  have hu : (top n e : ℝ) ≤ 4 * e := by exact_mod_cast top_le n hp
  rw [scale, ite_eq_right hz]
  have ht' := P.tail he hp
  change 2 * tolerance P.η * top n e * P.m.tailSum (P.price e) / n ≤ _
  calc
    _ ≤ 2 * tolerance P.η * top n e * P.quota e / n := by gcongr
    _ ≤ 2 * tolerance P.η * (4 * e) * P.quota e / n := by
      have := P.quota_ge he hp
      gcongr
    _ = _ := by unfold quota; field_simp; ring

theorem action_total :
    (∑ s ∈ Ico P.b n, P.action (P.owner s) s) ≤ P.η / 2 := by
  have h (e) (he : e ∈ P.ends) :
      (∑ s ∈ Ico P.b n with P.owner s = e, P.action e s) ≤
        8 * tests P.η * tolerance P.η := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ P.action_nn e _))
      (P.phase_total he)
    intro s hs
    obtain ⟨hs, hh⟩ := mem_filter.mp hs
    obtain ⟨hl, hu⟩ := mem_Ico.mp hs
    exact mem_Ico.mpr ⟨hh ▸ P.owner_le hl, P.lt_top hu hh⟩
  rw [P.fiber_sum _ P.action]
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hp := phases_pos P.η
  have ht := tests_pos P.η
  have hx := tolerance_pos P.pos
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr P.count) (by positivity)).trans_eq ?_
  unfold tolerance
  field_simp
  ring

/-- Positive part of the remaining comparison loss. -/
def error (S : Finset (Fin n)) := max (P.game.V S - P.earned P.exactSet S) 0

/-- Action shortfall relative to the full-information continuation. -/
def gap (R : Finset (Fin n)) (i : Fin n) :=
  (P.m.I i).mean fun v ↦
    regret (v / P.m.o) (P.threshold P.exactSet R i) (P.game.V R)

private theorem gap_nn (R i) : 0 ≤ P.gap R i :=
  sum_nonneg fun v hv ↦ mul_nonneg ((P.m.I i).mass_nonneg v hv) (regret_nn ..)

private theorem edge_gap {R : Finset (Fin n)} (hr : P.b ≤ R.card) (i) :
    P.m.step i (P.game.V R) - P.edge P.exactSet R i (P.earned P.exactSet R) ≤
      P.error R + P.gap R i := by
  have he : P.m.step i (P.game.V R) - P.edge P.exactSet R i (P.game.V R) =
      P.gap R i := by
    rw [P.step_eq, edge, gap, Law.mean, Law.mean, Law.mean, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← mul_sub]
    simp only [take, ite_eq_right (not_lt.mpr hr), decide_eq_true_eq, regret]
  have hx : P.game.V R ≤ P.earned P.exactSet R + P.error R := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (le_max_left ..)
  have hc : 0 ≤ P.error R := le_max_right _ _
  have hd := P.edge_le P.exactSet (i := i) (R := R) hc hx
  linarith only [he, hd]

private theorem local_error {S : Finset (Fin n)} (h : P.b < S.card) :
    P.error S ≤ down (liftChild P.error) S + P.cash S +
      𝔼 i ∈ S, P.gap (S.erase i) i := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  have hc : P.cash S = P.game.V S - P.m.bell P.game.V S := by
    rw [cash, ite_eq_right h.ne']
  refine max_le ?_ (add_nonneg (add_nonneg
    (expect_nonneg fun _ _ ↦ le_max_right _ _) ?_)
      (expect_nonneg fun _ _ ↦ P.gap_nn ..))
  · have ht (i) (hi : i ∈ S) :
        P.m.update P.game.V S i -
          P.edge P.exactSet (S.erase i) i (P.earned P.exactSet (S.erase i)) ≤
        liftChild P.error S i + P.gap (S.erase i) i :=
      P.edge_gap (by rw [card_erase_of_mem hi]; omega) i
    have hu := expect_le_expect ht
    rw [expect_sub_distrib, expect_add_distrib, ← P.earned_eq _ hn] at hu
    rw [hc, Phase.Market.bell, down, down]
    linarith only [hu]
  · rw [hc]
    exact sub_nonneg.mpr (P.game.dominates h)

private theorem gap_avg (s) :
    (𝔼 S ∈ slice (Fin n) (s+1), 𝔼 i ∈ S, P.gap (S.erase i) i) =
      P.action (P.owner s) s := by
  rw [slice, ← marked univ s (fun S i ↦ P.gap (S.erase i) i)]
  refine expect_congr rfl fun i hi ↦ ?_
  have hv (R) (hr : R ∈ (univ.erase i).powersetCard s) :
      P.gap ((insert i R).erase i) i = (P.m.I i).mean (fun v ↦
        regret (v / P.m.o)
          (lookup (univ.erase i) (P.labels (P.owner s)) P.game.V s
            (R ∩ P.labels (P.owner s))) (P.game.V R)) := by
    rw [erase_insert (insert_sample hi hr).1]
    simp only [gap, threshold, exactSet, (mem_powersetCard.mp hr).2]
  rw [expect_congr rfl hv]
  unfold Law.mean loss
  rw [expect_sum_comm]
  exact sum_congr rfl fun v _ ↦ (mul_expect ..).symm

/-- Uniform mean of the comparison error at size s. -/
def errorAt (s : ℕ) := 𝔼 S ∈ slice (Fin n) s, P.error S

private theorem advance (hs : s ∈ Ico P.b n) :
    P.errorAt (s+1) - P.errorAt s ≤ P.optionCost (s+1) + P.action (P.owner s) s := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hs
  have h := expect_le_expect (s := slice (Fin n) (s+1)) fun S hS ↦
    P.local_error (S := S) (by rw [mem_slice.mp hS]; omega)
  rw [expect_add_distrib, expect_add_distrib, shrink_all (by simpa using hu), P.gap_avg] at h
  unfold errorAt optionCost
  linarith only [h]

private theorem initial : P.errorAt P.b ≤ P.optionCost P.b := by
  refine expect_le_expect fun S hS ↦ ?_
  have hc := mem_slice.mp hS
  have he : P.game.V S = P.price P.b := by
    rw [P.game.terminal (by change S.card ≤ P.b; exact hc.le), P.z_eq, hc, P.self P.b_mem]
  rw [error, he, cash, ite_eq_left hc]
  refine max_le ?_ (mul_nonneg (P.price_mem _).1 (P.m.miss_mem ..).1)
  linarith only [P.suffix P.exactSet hc.le]

/-- The local comparison is summed over unconditional remaining sets.
Continuation error has already been replaced by its positive part. -/
theorem ideal :
    P.game.V univ - P.earned P.exactSet univ ≤ phases P.η * (2 * P.ξ) + P.η / 2 := by
  have hb : P.b ≤ n := by have := P.small_cut; omega
  have h := sum_le_sum fun s (hs : s ∈ Ico P.b n) ↦ P.advance hs
  rw [sum_Ico_sub P.errorAt hb, sum_add_distrib] at h
  have hfull : P.errorAt n = P.error univ := by
    have he : (univ : Finset (Fin n)).powersetCard n = {univ} := by
      simpa using powersetCard_self (univ : Finset (Fin n))
    rw [errorAt, slice, he, expect_singleton]
  refine (le_max_left _ (0 : ℝ)).trans ?_
  change P.error univ ≤ _
  rw [← hfull]
  linarith only [h, P.initial, P.cash_total, P.action_total]

/-- The complete loss estimate in units of the same-instance optimum. -/
theorem guarantee {read : Reader n} (ha : P.Accurate read) :
    1 - 4 * P.η ≤ P.earned read univ := by
  have hs : 1 - 2 * P.η ≤ P.game.V univ :=
    Horizon.short P.game ⟨P.pos, P.small⟩ P.cut
  linarith only [hs, P.ideal, P.encoding ha, P.rare, P.pos]

end Plan

private theorem zero_case (I : Instance n) (h : online I ≤ 0)
    {ε : ℝ} (he : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : Controller n 0 (2 ^ directBits ε), C.dateFree ∧
      (1-ε) * General.online (General.embed I) ≤ C.reward (General.embed I) none := by
  let π : Policy n := fun _ _ _ ↦ false
  have hp : General.Admissible π := by
    intro X _ l _ i v _
    simp [π]
  obtain ⟨C, hd, hc⟩ := coded_policy (General.embed I) hp
    (fun _ ↦ (⟨0, by positivity⟩ : Fin (2 ^ directBits ε)))
    (fun _ _ _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩)
  refine ⟨C, hd, ?_⟩
  rw [hc, Six.reward_embed, General.online_embed]
  exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he.2.le) h).trans
    (nonneg_play I π n univ [])

/-- Uniform near-linear writable memory suffices to approximate the unrestricted
online value on every finite-support instance. The controller ignores dates and uses no flags. -/
theorem exists_controller_ge_of_directBits (I : Instance n) {ε : ℝ}
    (he : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : Controller n 0 (2 ^ directBits ε), C.dateFree ∧
      (1-ε) * General.online (General.embed I) ≤ C.reward (General.embed I) none := by
  rcases le_or_gt (online I) 0 with h|h
  · exact zero_case I h he
  have hn : 0 < n := by
    by_contra! hh
    obtain rfl := Nat.eq_zero_of_le_zero hh
    simp [online, bellman] at h
  have hε := he.1
  let P : Plan n := ⟨⟨I, h⟩, hn, ε/100, by positivity, by linarith [he.2]⟩
  obtain ⟨read, ha, C, hd, hc⟩ := P.controller
  refine ⟨C, hd, ?_⟩
  rw [General.online_embed]
  have hh := P.guarantee ha
  rw [P.earned_full, le_div_iff₀ P.m.pos, ← hc] at hh
  exact (mul_le_mul_of_nonneg_right (show 1 - ε ≤ 1 - 4 * (ε/100) by linarith) h.le).trans hh

end ProphetSeparation.Online.Direct
