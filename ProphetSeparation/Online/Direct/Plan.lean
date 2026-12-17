module

public import ProphetSeparation.Online.Direct.Budget
public import ProphetSeparation.Online.Direct.Horizon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Dyadic phases

Each positive end e is followed backwards by a phase of length at most 3e.
The number of phases, their designated alphabet sizes and the expected
remaining designated counts at entrance have bounds independent of n.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Direct

open Finset

/-- Parameters for the policy on a nonempty instance. -/
structure Plan (n : ℕ) where
  m : Phase.Market n
  hn : 0 < n
  η : ℝ
  pos : 0 < η
  small : η ≤ 1

namespace Plan
variable {n : ℕ} (P : Plan n)

/-- Terminal block size. -/
def b := ⌊P.η^7 * n / 3⌋₊

/-- First positive end, when present. -/
def start := max P.b 1

/-- Dyadic candidates below the initial half, and the terminal size. -/
def ends :=
  insert P.b (((range (phases P.η - 1)).image (fun k ↦ P.start * 2^k)).filter
    fun e ↦ 2*e ≤ n)

/-- The number of labels before entering the phase with end e. -/
def top (n e : ℕ) := if e = 0 then 1 else if 4*e ≤ n then 2*e else n

/-- End corresponding to the number of labels after the current offer. -/
def owner (s : ℕ) :=
  (insert P.b (P.ends.filter (· ≤ s))).max' (insert_nonempty ..)

theorem cut : 3 * (P.b : ℝ) ≤ P.η^7 * n := by
  have := P.pos
  unfold b
  linarith [Nat.floor_le (by positivity : 0 ≤ P.η^7 * n / 3)]

theorem small_cut : 2*P.b ≤ n := by
  have h : 2 * (P.b : ℝ) ≤ n := by
    have hu := pow_le_one₀ P.pos.le P.small (n := 7)
    linarith [P.cut, Nat.cast_nonneg (α := ℝ) P.b,
      mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) hu]
  exact_mod_cast h

theorem ratio : (n : ℝ) < P.start * 6 * (1/P.η)^7 := by
  have h := P.pos
  have hb : P.η^7 * n / 3 < P.b + (1 : ℝ) := Nat.lt_floor_add_one _
  have hs : (P.b : ℝ) + 1 ≤ 2 * P.start := by
    exact_mod_cast (show P.b + 1 ≤ 2 * P.start by unfold start; omega)
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
  linarith

theorem count : P.ends.card ≤ phases P.η := by
  unfold ends
  refine (card_insert_le ..).trans (Nat.add_le_add_right
    ((card_filter_le ..).trans card_image_le) 1 |>.trans ?_)
  rw [card_range]
  have := phases_pos P.η
  omega

theorem b_mem : P.b ∈ P.ends := mem_insert_self ..

variable {e s : ℕ}

theorem shape (he : e ∈ P.ends) :
    P.b ≤ e ∧ 2*e ≤ n ∧ (0 < e → ∃ k, e = P.start * 2^k) := by
  rcases mem_insert.mp he with rfl|he
  · refine ⟨le_rfl, P.small_cut, fun h ↦ ⟨0, ?_⟩⟩
    simp [start, show 1 ≤ P.b from h]
  obtain ⟨hi, hn⟩ := mem_filter.mp he
  obtain ⟨k, _, rfl⟩ := mem_image.mp hi
  exact ⟨(le_max_left ..).trans (Nat.le_mul_of_pos_right _ (by positivity)), hn,
    fun _ ↦ ⟨k, rfl⟩⟩

theorem separated (he : e ∈ P.ends) (h : P.b < e) : 2*P.b ≤ e := by
  by_cases hb : P.b = 0
  · omega
  obtain ⟨k, hk⟩ := (P.shape he).2.2 (by omega)
  rw [start, max_eq_left (Nat.one_le_iff_ne_zero.mpr hb)] at hk
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    rw [hk, pow_succ, ← mul_assoc]
    have := Nat.le_mul_of_pos_right P.b (show 0 < 2^k by positivity)
    omega

theorem binary : 1/P.η ≤ (2 : ℝ) ^ Nat.clog 2 ⌈1/P.η⌉₊ :=
  (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _)

private theorem include_power (k) (h : 2 * (P.start * 2^k) ≤ n) :
    P.start * 2^k ∈ P.ends := by
  refine mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨k, mem_range.mpr ?_, rfl⟩, h⟩)
  by_contra! hk
  let L := Nat.clog 2 ⌈1/P.η⌉₊
  have he : 7*L + 3 ≤ k := by unfold phases at hk; unfold L; omega
  have hp : (n : ℝ) < P.start * 2^k := by
    have hη := P.pos
    calc
      _ < _ := P.ratio
      _ ≤ P.start * 8 * ((2 : ℝ)^L)^7 := by gcongr; norm_num; exact P.binary
      _ = P.start * (2 : ℝ)^(7*L + 3) := by rw [pow_add, mul_comm 7 L, pow_mul]; ring
      _ ≤ _ := by gcongr; norm_num
  have : n < P.start * 2^k := by exact_mod_cast hp
  omega

theorem next_end (he : e ∈ P.ends) :
    2*(if e = 0 then 1 else 2*e) ≤ n →
    (if e = 0 then 1 else 2*e) ∈ P.ends := by
  intro ht
  split_ifs at ht ⊢ with hz
  · have hb := (P.shape he).1
    have hs : P.start * 2^0 = 1 := by simp [start, show P.b = 0 by omega]
    rw [← hs]
    exact P.include_power _ (by rwa [hs])
  · obtain ⟨k, hk⟩ := (P.shape he).2.2 (by omega)
    have hh : 2*e = P.start * 2^(k+1) := by rw [hk, pow_succ]; ring
    rw [hh]
    exact P.include_power _ (by rwa [← hh])

theorem member (s) : P.owner s ∈ P.ends := by
  have h : P.owner s ∈ insert P.b (P.ends.filter (· ≤ s)) :=
    max'_mem (insert P.b (P.ends.filter (· ≤ s))) (insert_nonempty ..)
  exact (mem_insert.mp h).elim (fun he ↦ he.symm ▸ P.b_mem) fun hf ↦ (mem_filter.mp hf).1

theorem le_owner (he : e ∈ P.ends) (hs : e ≤ s) : e ≤ P.owner s :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨he, hs⟩))

theorem owner_le (hs : P.b ≤ s) : P.owner s ≤ s := by
  apply max'_le
  intro e he
  exact (mem_insert.mp he).elim (fun h ↦ h.symm ▸ hs) fun h ↦ (mem_filter.mp h).2

theorem owner_mono : Monotone P.owner := by
  intro s t h
  apply max'_le
  intro e he
  rcases mem_insert.mp he with rfl|he
  · exact (P.shape (P.member t)).1
  exact P.le_owner (mem_filter.mp he).1 ((mem_filter.mp he).2.trans h)

theorem self (he : e ∈ P.ends) : P.owner e = e :=
  le_antisymm (P.owner_le (P.shape he).1) (P.le_owner he le_rfl)

theorem lt_top (h : s < n) (he : P.owner s = e) : s < top n e := by
  have hm := he ▸ P.member s
  have hx (r) (hr : r ∈ P.ends) (hl : r ≤ s) : r ≤ e := he ▸ P.le_owner hr hl
  unfold top
  split
  next hz =>
    by_contra! ht
    have hu := hx 1 (by simpa [hz] using P.next_end hm (by simp [hz]; omega)) ht
    omega
  next hz =>
    split
    next hu =>
      by_contra! ht
      have hv := hx (2*e) (by simpa [hz] using P.next_end hm (by simp [hz]; omega)) ht
      omega
    exact h

theorem top_bounds (he : e ∈ P.ends) : e < top n e ∧ top n e ≤ n := by
  have := P.hn
  have := (P.shape he).2.1
  unfold top
  split_ifs <;> omega

/-- Normalized strict-tail quota at a positive end. -/
def quota (e : ℕ) := (tests P.η : ℝ) * n / e

/-- Cash value at a phase end. -/
def price (e : ℕ) := if e = 0 then 0 else P.m.price (P.quota e)

theorem price_mem (e) : P.price e ∈ Set.Icc (0 : ℝ) 2 := by
  unfold price
  split
  · constructor <;> norm_num
  exact P.m.price_mem _

theorem price_mono : Monotone P.price := by
  intro s t h
  by_cases hs : s = 0
  · rw [hs, price, ite_eq_left rfl]
    exact (P.price_mem _).1
  rw [price, price, ite_eq_right hs, ite_eq_right (by omega)]
  apply P.m.price_anti
  unfold quota
  gcongr

/-- The auxiliary game for this schedule. -/
def game : Game n where
  m := P.m
  b := P.b
  z := P.price ∘ P.owner
  mono := P.price_mono.comp P.owner_mono
  nn _ := (P.price_mem _).1

/-- Designated labels tracked by the record at e. -/
def labels (e : ℕ) := P.game.designated e (tolerance P.η)

theorem quota_ge (he : e ∈ P.ends) (h : 0 < e) : 1 ≤ P.quota e := by
  have ht : (1 : ℝ) ≤ tests P.η := by exact_mod_cast tests_pos P.η
  have hn : (e : ℝ) ≤ n := by exact_mod_cast (show e ≤ n by have := (P.shape he).2.1; omega)
  rw [quota, le_div_iff₀ (by positivity), one_mul]
  exact hn.trans (le_mul_of_one_le_left (by positivity) ht)

theorem tail (he : e ∈ P.ends) (h : 0 < e) :
    P.m.tailSum (P.price e) ≤ P.quota e := by
  rw [price, ite_eq_right h.ne']
  exact P.m.price_tail (P.quota_ge he h)

theorem weak (he : e ∈ P.ends) (h : 0 < P.price e) :
    P.quota e < ∑ i, P.m.prob (P.price e) i := by
  have hp : 0 < e := by by_contra! hz; simp [price, Nat.eq_zero_of_le_zero hz] at h
  rw [price, ite_eq_right hp.ne'] at h ⊢
  exact P.m.price_weak (P.quota_ge he hp) h

theorem z_eq (s : ℕ) : P.game.z s = P.price (P.owner s) := by
  simp only [game, Function.comp_apply]

theorem unchanged (hs : P.b < s) (he : s ∉ P.ends) :
    P.game.z s ≤ P.game.z (s-1) := by
  rw [z_eq, z_eq]
  apply P.price_mono
  have hm := P.member s
  have h := P.owner_le hs.le
  have hne : P.owner s ≠ s := fun h ↦ he (h ▸ hm)
  exact P.le_owner hm (by omega)

theorem fiber_sum (U : Finset ℕ) (v : ℕ → ℕ → ℝ) :
    (∑ s ∈ U, v (P.owner s) s) =
      ∑ e ∈ P.ends, ∑ s ∈ U with P.owner s = e, v e s := by
  rw [← sum_fiberwise_of_maps_to (fun s (_ : s ∈ U) ↦ P.member s)]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun s hs ↦ by rw [(mem_filter.mp hs).2]

theorem top_le (n : ℕ) (he : 0 < e) : top n e ≤ 4*e := by
  unfold top
  split_ifs <;> omega

private theorem cost (he : e ∈ P.ends) (hp : 0 < e) :
    (e : ℝ) * P.m.total (P.price e) ≤ 2 * tests P.η * n := by
  have hu : P.m.total (P.price e) ≤ 2 * P.quota e := by
    linarith only [P.m.total_le (P.price_mem e).1, P.quota_ge he hp, P.tail he hp]
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans_eq ?_
  unfold quota
  field_simp

private theorem bulk (he : e ∈ P.ends) {r} (hr : r ∈ P.ends) :
    (∑ _s ∈ Ico P.b e with P.owner _s = r, P.m.total (P.price r)) ≤
      2 * tests P.η * n := by
  let U := (Ico P.b e).filter fun s ↦ P.owner s = r
  have hn := (P.shape he).2.1
  have hb (s) (hs : s ∈ U) : r ≤ s ∧ s < top n r := by
    obtain ⟨hu, hh⟩ := mem_filter.mp hs
    obtain ⟨hl, ht⟩ := mem_Ico.mp hu
    exact ⟨hh ▸ P.owner_le hl, P.lt_top (by omega) hh⟩
  rw [sum_const, nsmul_eq_mul]
  by_cases h : r = 0
  · have hu : U ⊆ range 1 := fun s hs ↦ mem_range.mpr (by
      simpa [h, top] using (hb s hs).2)
    have hc : (U.card : ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card hu).trans_eq (card_range _)
    have hm : P.m.total (P.price r) ≤ n := by
      simpa [Phase.Market.total] using sum_le_sum (s := (univ : Finset (Fin n)))
        (fun i _ ↦ (P.m.G_mem i (P.price_mem r).1).2)
    have ht : 1 ≤ (tests P.η : ℝ) := by exact_mod_cast tests_pos P.η
    exact (mul_le_of_le_one_left (P.m.total_nn (P.price_mem r).1) hc).trans
      (hm.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have hu : U ⊆ Ico r (2*r) := by
    intro s hs
    obtain ⟨hl, ht⟩ := hb s hs
    have hh := (mem_Ico.mp (mem_filter.mp hs).1).2
    refine mem_Ico.mpr ⟨hl, ?_⟩
    unfold top at ht
    split_ifs at ht <;> omega
  have hc : U.card ≤ r := (card_le_card hu).trans (by rw [Nat.card_Ico]; omega)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (P.m.total_nn (P.price_mem r).1)).trans (P.cost hr (Nat.pos_of_ne_zero h))

theorem weights (he : e ∈ P.ends) :
    (∑ i, P.game.weight i e) ≤ 2 * tests P.η * (phases P.η + 1) * (n : ℝ) := by
  have hb := (P.shape he).1
  have h0 : (∑ s ∈ range P.b, P.m.total (P.price (P.owner s))) ≤ 2 * tests P.η * n := by
    by_cases hz : P.b = 0
    · rw [hz, range_zero, sum_empty]
      positivity
    refine (sum_le_sum (g := fun _ ↦ P.m.total (P.price P.b)) fun s _ ↦
      P.m.total_anti (P.price_mono (P.shape (P.member s)).1)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact P.cost P.b_mem (Nat.pos_of_ne_zero hz)
  have h1 : (∑ s ∈ Ico P.b e, P.m.total (P.price (P.owner s))) ≤
      phases P.η * (2 * tests P.η * (n : ℝ)) := by
    rw [P.fiber_sum _ (fun r _ ↦ P.m.total (P.price r))]
    refine (sum_le_sum (fun _ hr ↦ P.bulk he hr)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr P.count) (by positivity)
  unfold Game.weight
  rw [sum_comm]
  simp only [P.z_eq]
  change (∑ s ∈ range e, P.m.total (P.price (P.owner s))) ≤ _
  rw [sum_Ico_eq_sub _ hb] at h1
  linarith only [h0, h1]

theorem label_mass (he : e ∈ P.ends) :
    (P.labels e).card * ((e : ℝ) * tolerance P.η) ≤
      2 * tests P.η * (phases P.η + 1) * (n : ℝ) := by
  by_cases h : e = 0
  · rw [h, Nat.cast_zero, zero_mul, mul_zero]
    positivity
  have hu (i) (hi : i ∈ P.labels e) : (e : ℝ) * tolerance P.η ≤ P.game.weight i e := by
    rw [labels, Game.designated, ite_eq_right h] at hi
    exact (mem_filter.mp hi).2.le
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum hu).trans
    ((sum_le_univ_sum_of_nonneg fun i ↦ P.game.weight_nn i e).trans (P.weights he))

theorem tolerance_small : tolerance P.η ≤ 1 := by
  have hp : 1 ≤ (phases P.η : ℝ) := by exact_mod_cast phases_pos P.η
  have ht : 1 ≤ (tests P.η : ℝ) := by exact_mod_cast tests_pos P.η
  unfold tolerance
  have hh := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 16) ht) hp
  exact (div_le_one (by linarith)).mpr (P.small.trans hh)

theorem alphabet (he : e ∈ P.ends) : (P.labels e).card ≤ names P.η := by
  have hτ := tolerance_pos P.pos
  have ht : 1 ≤ (tests P.η : ℝ) := by exact_mod_cast tests_pos P.η
  have hp := P.pos
  have hh : ((P.labels e).card : ℝ) ≤
      12 * tests P.η * (phases P.η + 1) * (1/P.η)^7 / tolerance P.η := by
    rw [le_div_iff₀ hτ]
    by_cases hz : e = 0
    · have hb := (P.shape he).1
      have hu : (P.labels e).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
      have hr := P.ratio
      rw [start, show P.b = 0 by omega, max_eq_right (Nat.zero_le _), Nat.cast_one,
        one_mul] at hr
      refine (mul_le_of_le_one_right (Nat.cast_nonneg _) P.tolerance_small).trans
        ((Nat.cast_le.mpr hu).trans (hr.le.trans ?_))
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (show (6 : ℝ) ≤ 12 * tests P.η by linarith).trans
        (le_mul_of_one_le_right (by positivity) (by simp))
    have hstart : P.start ≤ e := max_le (P.shape he).1 (by omega)
    have hu : (n : ℝ) ≤ e * 6 * (1/P.η)^7 :=
      P.ratio.le.trans (by gcongr)
    have he' : 0 < (e : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    apply le_of_mul_le_mul_left _ he'
    linarith only [P.label_mass he, mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 2 * (tests P.η : ℝ) * (phases P.η + 1) by positivity)]
  exact Nat.cast_le (α := ℝ) |>.mp (hh.trans (Nat.le_ceil _))

theorem fits (he : e ∈ P.ends) :
    4 * ((top n e : ℝ)/n * (P.labels e).card) + 2 * tests P.η ≤ capacity P.η := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr P.hn
  have hτ := tolerance_pos P.pos
  refine le_trans ?_ (Nat.le_ceil _)
  apply add_le_add_left
  by_cases hz : e = 0
  · have hu : ((P.labels e).card : ℝ) ≤ n := by
      exact_mod_cast (card_le_univ (P.labels e)).trans_eq (Fintype.card_fin _)
    rw [hz, top, ite_eq_left rfl, Nat.cast_one]
    have hm : (1 : ℝ)/n * (P.labels 0).card ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hn, mul_one]
      rwa [hz] at hu
    have ht : 1 ≤ (tests P.η : ℝ) := by exact_mod_cast tests_pos P.η
    rw [le_div_iff₀ hτ]
    refine (mul_le_of_le_one_right (by positivity) P.tolerance_small).trans ?_
    exact (show 4 * ((1 : ℝ)/n * (P.labels 0).card) ≤ 32 * tests P.η by linarith).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  have hu : (top n e : ℝ) ≤ 4 * e := by exact_mod_cast top_le n (Nat.pos_of_ne_zero hz)
  refine le_trans (b := 4 * (4 * (e : ℝ)/n * (P.labels e).card)) (by gcongr) ?_
  field_simp
  linarith only [P.label_mass he]

end Plan
end ProphetSeparation.Online.Direct
